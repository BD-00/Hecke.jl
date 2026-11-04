#=
add_verbosity_scope(:RayClass)
set_verbosity_level(:RayClass, 1)

add_assertion_scope(:RayClass)
set_assertion_level(:RayClass, 1)
=#

#TODO: rename iso to map
#TODO: replace .section with preimage

mutable struct UnitGroupCtx
  G::FinGenAbGroup
  iso
  gens
  function UnitGroupCtx(G, iso::S, gens::T) where {S, T}
    return new(G, iso, gens)
  end
end

#Compute the multiplicative group (O/P^k)* using the exact sequence
#1 -> 1+P/1+P^k -> (O/P^k)* -> (O/P)* -> 1.

#Order of (O/P)* is q^deg(P)-1, where deg(P) = f(P|<min(P)>)*deg(min(P)).
#Note that degree(p) outputs the inertia degree.

function unit_group_mod_P_pow(P::GenOrdIdl, k::Int)
  O = P.order

  G1, iso1, gens1 = Hecke.one_unit_quotient_with_ctx(P, k)
  G2, iso2, gens2, mu2, func, func_mod_k = Hecke.mult_group_of_residue_field(P, k)

  #mu1: 1+P/1+P^k -> (O/P^k)* (actually O -> O)
  mu1 = map_with_preimage_from_func(func_mod_k, func_mod_k, O, O)

  #Operation in (O/P^k)*
  oper = (x,y) -> func_mod_k(x*y)

  ctx = B_from_A_and_C(G1, G2, mu1, mu2, iso1, iso2, gens1, gens2, func, oper) #ERROR for Q, 2
  return ctx.G3, ctx.iso3, ctx.gens3
end


#Construct O -> FP -> FP*, FP::FqField and FP*::FinGenAbGroup where
#phi1: O -> FP with preimage
#phi2: FP -> FP* with generator of FP* in FP.
#mu: O -> FP with preimage
#Note that only the preimages of phi2 are given, phi2.header.image is not defined.
function mult_group_of_residue_field(P::GenOrdIdl, k::Int)
  O = P.order
  P_pow_k = P^k
  FP, phi1 = residue_field(O, P)
  G, phi2 = unit_group(FP)

  @hassert :RayClass 3 order(G) == order(defining_constant_field(O.F))^(degree(P)*degree(minimum(P)))-1
  G.rels = matrix(ZZ, 1, 1, [order(G)])

  func_mod_k = x -> mod(x, P_pow_k)
  preim_mod_k = x-> func_mod_k(phi1.header.preimage(x)) #FP -> O mod P^k
  mu = map_with_preimage_from_func(phi1.header.image, preim_mod_k, O, FP) #iso: O -> FP
  
  #isomorphism between G and FP(*):
  gen_q = phi2.generator #FqFieldElem generating FP*

  #G -> FP(*)
  im_func = x -> gen_q^x[1]

  #FP(*) -> G
  preim_func = x -> G([disc_log(gen_q, x)])

  iso = map_with_preimage_from_func(im_func, preim_func, G, FP)

  #map from G to O mod P^k:
  #preim_gen = preim_mod_k(gen_q)
  func = (x, gens) -> powermod(gens[1], x[1], P_pow_k) #problem: negative x
  return G, iso, [gen_q], mu, func, func_mod_k
end


#CRT
#Compute (O/m)*=(O/mfin)* x (O/minf)* 
function unit_group_mod_m(m::Divisor)
  F = m.function_field

  Mfin, Minf = ideals(m)
  fac_fin = factor(Mfin)
  fac_inf = factor(Minf)

  #unit_groups_fin = Dict{Hecke.GenOrdIdl, UnitGroupCtx}()
  #unit_groups_inf = Dict{Hecke.GenOrdIdl, UnitGroupCtx}()
  unit_groups = Dict{Hecke.GenOrdIdl, Hecke.UnitGroupCtx}() 

  S = []
  r = []

  #Compute (O/P^k)* for all P^k | m for finite and infinite ideals.
  for P in keys(fac_fin)
    push!(S, P)
    k = fac_fin[P]
    push!(r, k)
    G, iso, gens = Hecke.unit_group_mod_P_pow(P, k)
    unit_groups[P] = Hecke.UnitGroupCtx(G, iso, gens)
  end

  for P in keys(fac_inf)
    push!(S, P)
    k = fac_inf[P]
    push!(r, k)
    G, iso, gens = Hecke.unit_group_mod_P_pow(P, k)
    unit_groups[P] = Hecke.UnitGroupCtx(G, iso, gens)
  end

  rels = block_diagonal_matrix([unit_groups[P].G.rels for P in S])
  G = abelian_group(rels)
  G.rels = rels

  gens = reduce(vcat, [unit_groups[P].gens for P in S])

  #map from G to F
  func = function(g, S, unit_groups, r)
    x = []
    idx = 1
    for i in 1:length(S) 
      P = S[i]
      len = length(unit_groups[P].gens)
      x_i = unit_groups[P].iso(g[idx:idx+len])
      push!(x, x_i)
      idx += len
    end
    return weak_approximation(S, x, r, gens)
  end
  func_inv = function(c, r, unit_groups, G)
    g = matrix(ZZ, 1, 0, [])
    for i in 1:length(S)
      P = S[i]
      O = P.order
      P_pow = P^r[i]
      c_num = numerator(c, O)
      c_den = denominator(c, O)
      u = mod(c_num*invmod(c_den, P_pow), P_pow)
      g_i = unit_groups[P].iso.section(u)
      hcat!(g, g_i.coeff)
    end
    return G(g)
  end
  iso_map = x -> func(x, S, unit_groups, r)
  iso_map_inv = x -> func_inv(x, r, unit_groups, G)
  iso = map_with_preimage_from_func(iso_map, iso_map_inv, G, F)
  return UnitGroupCtx(G, iso, gens)
end

################################################################################
#
#  Weak Approximation
#
################################################################################

#TODO: adapt to get smaller result?
#u Vector with quotients gen_P/prod(gen_Q, Q not P)
function weak_approximation(S::Vector, x::Vector, r::Vector{Int})
  P = S[1]
  F = order(P).F
  gen_P = F(P.gen_two)
  u_den = gen_P
  u = [gen_P^2]
  y = [gen_P^r[1]]
  len = length(S)

  for i in 2:len
    P = S[i]
    gen_P = F(P.gen_two)
    u_den *= gen_P
    push!(u, gen_P^2)
    push!(y, gen_P^r[i])
  end
  u./=u_den
  #=
  for i in 1:len #test u
    Du = Hecke.divisor(u[i])
    for j in 1:len
      val_u = valuation(Du, S[j])
      if i == j
        @assert val_u == 1
      else
        @assert val_u == -1
      end
    end
  end #end test

  for i in 1:len #test y
    @assert valuation(Hecke.divisor(y[i]), S[i]) == r[i]
  end
  =#
  z = step_3(S, x, r, u)# + step_3(S, y, r, u) 
  return z
end

function step_3(S::Vector, y::Vector, r::Vector{Int}, u::Vector)
  len = length(r)
  t = minimum([valuation(Hecke.divisor(y[i]), P) for i in 1:len for P in S])
  s = maximum(r) - t

  w = inv(1+u[1]^s)
  #@assert valuation(Hecke.divisor(w-1), S[1]) > r[1]-t #test

  #=
  Dw = Hecke.divisor(w)#test
  for j in 2:len #test
    @show 1, j
    @assert valuation(Dw, S[j]) > r[j]-t
  end
  =#
  
  z = y[1]*w
  for i in 2:len #compute w_i
    w = inv(1+u[i]^s)
    #=
    Dw = Hecke.divisor(w)#test
    for j in 1:len #test ierate over primes
      @show i,j
      if i==j
        @assert valuation(Hecke.divisor(w-1), S[i]) > r[i]-t
      else
        @assert valuation(Dw, S[j]) == s > r[j]-t #ERROR
      end
    end #end test
    =#
    z += y[i]*w
  end
  #=
  for i in 1:len #test
    @assert valuation(divisor(z-y[i]), S[i]) > r[i]
  end
  =#
  return z
end


function test_weak_approximation(z, S, x, r)
  for i in 1:length(r)
    @show i
    @assert valuation(divisor(z-x[i]), S[i]) >=  r[i] # == r[i]
  end
end

################################################################################
#
#  p-class group
#
################################################################################

function class_group_p(F::Generic.AbsSimpleFunctionField)
  #B = basis_of_differentials(F)
  #dx = differential(separating_element(F))
  Fq = defining_constant_field(F)
  Fp = base_field(Fq)
  Fp_basis = basis(Fq)
  p = order(Fp)

  Ofin = finite_maximal_order(F)
  J_fin = codifferent(Ofin)

  Oinf = infinite_maximal_order(F)
  kx = base_ring(F)
  x = gen(kx)
  J_inf = (1//x)^2 * codifferent(Oinf)

  RRCtx = Hecke._riemann_roch_space_with_ctx(J_fin, J_inf, F)

  #Hecke.test_RRspace(RRCtx, J_fin, J_inf)
  #Hecke.test_RRmap(RRCtx)

  #TODO: empty RR case

  #Compute generators of RR space over Fp, since cartier op is Fp-linear:
  gens = [c*g for g in RRCtx.RR_basis for c in Fp_basis]

  #Compute representation matrix of (id - cartier operator) w.r.t. Fp-basis of RR space
  #for row vectors, so x->x*Mrep
  B_im = [b - Hecke.cartier_operator(b) for b in gens]

  Mrep = reduce(vcat, [Hecke.to_Fp_row(preimage(RRCtx.map, a)) for a in B_im]) #TODO: ignore 0?

  #Compute right kernel (x*Mrep = 0)
  K = kernel(Mrep) #basis elements row-wise

  #Generators of kernel:
  kernel_gens = change_base_ring(Fq, K)*gens
  V = vector_space(Fp, nrows(K))

  Hecke.test_kernel(kernel_gens) #test

  #disclog for elem in kernel using disclog in whole RR-space resp. F
  function disclog_kernel(a::Generic.AbsSimpleFunctionFieldElem, RRCtx, K)
    a_v = Hecke.to_Fp_row(preimage(RRCtx.map, a)) #elem in Fp-vectorspace of RR
    u = solve(K, a_v) #a_v = u*K -> coordinates w.r.t. kernel basis
    return u
  end

  #test
  function test_disclog_kernel(kernel_gens, V, RRCtx, K)
    println("run kernel test")
    F = function_field(RRCtx.D)
    Fq = defining_constant_field(F)
    v = collect(V)
    kernel_elems = [(change_base_ring(Fq, v[i].v)*kernel_gens)[1] for i in 1:length(V)]
    for i in 1:length(kernel_elems)
      @assert v[i].v == disclog_kernel(kernel_elems[i], RRCtx, K)
    end
  end
  #a->V(disclog_kernel(a))
  test_disclog_kernel(kernel_gens, V, RRCtx, K) #test

  #Fp-iso: divisor in class group -> elem in kernel
  
  function Div_to_kernel(D::Divisor)
    F = function_field(D)
    p = characteristic(F)
    princ_div = p.d*D
    bool, a = is_principal_with_data(princ_div)
    @assert bool #input should always be in p-class group

    #map (1/a)da to b dx, so b = 1/a * delta_x(a)
    return inv(a)*Hecke.nth_derivative(a, 1)
  end


  #find a in funfield such that p*D = (a) for a divisor D:

  #divisor of degree one:
  D_one = Hecke.divisor_of_degree_one(F)
  @assert degree(D_one) == 1 #test
  #basis a_i for candidates a:
  candidates_ctx = Hecke.riemann_roch_space_with_ctx(genus(F)*p.d*D_one) #candidates for a
  #generators over Fp:
  candidates_gens = [c*g for g in candidates_ctx.RR_basis for c in Fp_basis]
  #a_i' for a_i in basis of candidates
  candidates_dx = [Hecke.nth_derivative(a, 1) for a in candidates_gens]
  len = length(candidates_dx)

  #collect k(x)-coordinates of a_i' - b * a_i
  coordinate_dict = Dict{Int, Vector}()
  Rfin = coefficient_ring(Ofin) #k(x)

  p_torsion_basis = Divisor[]
  for b in kernel_gens
    #TODO: function that maps to Fp-module?
    #common denominator of coordinates of a_i' - b * a_i for all i:
    common_den = one(Rfin)
    #maximum of degree difference between num and den of coordinates:
    max_degs = Int[]
    for i in 1:len
      #a_i' - b * a_i:
      w = candidates_dx[i]-b*candidates_gens[i]
      c = coordinates(w)
      coordinate_dict[i] = c
      max_deg = maximum(map(x->degree(numerator(x))-degree(denominator(x)), c))
      push!(max_degs, max_deg)
      common_den = lcm(mapreduce(denominator, lcm, c), common_den)
    end
    max_deg = maximum(max_degs) + degree(common_den)
    t = gen(Rfin)
    B = [t^i for i in 0:max_deg]#TODO: used?
    #express each a_i' - b * a_i in Fp_basis w.r.t. its coordinates
    fp_coordinates = Vector{FqFieldElem}[]
    for i in 1:len
      coordinate_dict[i].*= common_den
      kx_coord = Rfin.(coordinate_dict[i])
      fp_coeff = FqFieldElem[]
      for c in kx_coord
        fp_coeff = vcat(fp_coeff, Hecke.extract_fp_coefficients(c, max_deg))
      end
      #map coordinates to Fp-module
      push!(fp_coordinates, fp_coeff)
    end
    fp_coordinate_matrix = matrix(Fp, fp_coordinates)
    #basis for coefficients of `a` satisfying p*D = a
    coeff_basis = kernel(fp_coordinate_matrix)
    a = (Fq.(coeff_basis[1:1, :])*candidates_gens)[1]
    push!(p_torsion_basis, divexact(divisor(a), p.d))
  end
  return p_torsion_basis
end

#differential omega = a dx
function cartier_operator(a::Generic.AbsSimpleFunctionFieldElem)
  F = parent(a)
  p = characteristic(F) #ZZRingElem
  a = nth_derivative(a, p.d-1)
  @assert isequal(pth_root(-a)^p,-a) #test
  return pth_root(-a)
end

#Computes the derivative of f w.r.t. the separating element
function derivative_in_sep_elem(f::Generic.AbsSimpleFunctionFieldElem)
  F = parent(f)
  y = gen(F)
  y_diff = differential(y).f
  C = coefficients(f)
  Cdiff = F.(derivative.(C))
  z = Cdiff[1]
  for (i, c) in enumerate(C)
    i == 1 && continue
    z += Cdiff[i]*y^(i-1)+c*(i-1)*y^(i-2)*y_diff
  end
  return z
end

function nth_derivative(f::Generic.AbsSimpleFunctionFieldElem, n::Int)
  F = parent(f)
  i = 0
  while i < n
    fden = denominator(f)
    fnum = f*fden
    dfnum = derivative_in_sep_elem(fnum)
    dfden = derivative(fden)
    f = (dfnum * fden - fnum * dfden)//F(fden^2) #TODO: prettify
    i+=1
  end
  return F(f)
end

#TODO: move
#TODO: use Fp vectorspace of fixed length instead?
function extract_fp_coefficients(z::FqPolyRingElem, degree_bound::Int)
  Fq = base_ring(parent(z))
  d = degree(z)
  @assert d<=degree_bound #test?
  l = degree(Fq)
  if l == 1
    return vcat(collect(coefficients(z)), zeros(Fq, degree_bound-d))
  else
    Fp = base_field(Fq)
    fp_coefficients = zeros(Fp, l*(degree_bound+1))
    idx = 1
    for i in 0:d
      z_i = coeff(z, i) #in Fq
      if iszero(z_i)
        idx += l
      else
        for j in 0:l-1
          fp_coeff = coeff(z_i, j) #in Fp
          if !iszero(fp_coeff)
            fp_coefficients[idx] = fp_coeff
          end
          idx += 1
        end
      end
    end
  end
  return fp_coefficients
end

#TODO: move and rename to nth_root?
function AbstractAlgebra.divexact(D::Divisor, n)
  I, J = ideals(D)

  assure_has_support(D)

  fin_supp = D.finite_support
  inf_supp = D.infinite_support

  Inew = ideal(order(I), one(order(I)))
  Jnew = ideal(order(J), one(order(J)))

  Dict_fin = Dict{Hecke.GenOrdIdl, Int}()
  for (p, e) in fin_supp
    e_new = divexact(e, n)
    Inew *= p^e_new
    Dict_fin[p] = e_new
  end

  Dict_inf = Dict{Hecke.GenOrdIdl, Int}()
  for (p, e) in inf_supp
    e_new = divexact(e, n)
    Jnew *= p^e_new
    Dict_inf[p] = e_new
  end

  Dnew = Divisor(fractional_ideal(Inew), fractional_ideal(Jnew))

  Dnew.finite_support = Dict_fin
  Dnew.infinite_support = Dict_inf

  return Dnew
end

function to_Fp_row(v::AbstractAlgebra.Generic.FreeModuleElem{FqFieldElem})::FqMatrix
  V = parent(v)
  Fq = base_ring(V)
  l = degree(Fq)
  if is_one(l)
    return v.v
  else
    return matrix(base_field(Fq), 1, l*rank(V), [coeff(v_i, j) for v_i in v.v for j in 0:l-1])
  end
end
#TODO: test with RR and both bases

################################################################################
#
#  Tests
#
################################################################################



#test pth_root of poly in k[x]
function test_pth_root(R::FqPolyRing)
  k = base_ring(R)
  p = characteristic(k)
  c = rand(k, 4)
  h = R(c)
  hp = h^p
  g = deflate(hp, p.d)
  g = map_coefficients(pth_root, g)
  @assert isequal(g,h)
end


#=
#test iso to Fp-vectorspace
#TODO: update
function test_RRmap(RRCtx)#::RiemannRochCtx)
  iso = RRCtx.map
  V = domain(iso)
  v = collect(V)
  RR = [(v[i].v*RRCtx.gens)[1] for i in 1:length(V)]
  for i in 1:length(RR)
    w = V(v[i])
    x = RR[i]
    @assert x == iso(w)
    @assert preimage(iso, x) == v[i]
  end
end

  #TODO: test via inverse ideals and in
#test whether generators g_i satisfy D+(g_i) >= 0 
function test_RRspace(RRCtx, J_fin, J_inf)
  Oinf = order(J_inf)
  F = function_field(Oinf)
  for g in RRCtx.gens
    @assert g in J_fin
    g2 = F(denominator(J_inf))*g
    @assert mod(Oinf(g2), numerator(J_inf)) == 0
  end
end
=#

function test_kernel(kernel_gens)
  for g in kernel_gens
    @assert cartier_operator(g) == g
  end
end


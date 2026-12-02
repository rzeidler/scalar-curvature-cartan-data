module
public import CartanDetection.Lib.AmbientTorus
public import CartanDetection.Lib.CharacterExp
public import CartanDetection.Lib.FundamentalModules
public import CartanDetection.Lib.RealToralRoots
public import CartanDetection.Lib.CompactRootSpeed
public import CartanDetection.Lib.CompactSemisimple
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! An ordered fundamental list for a compact simply connected group, adapted to a given maximal
torus and a regular point of its Lie algebra.

The complexified Lie algebra of the torus is a Cartan subalgebra of `ℂ ⊗ 𝔲`. Its roots restrict
to the real torus as `i` times the real roots (`adjointRoots`), the regular point determines a
base, and the fundamental modules of that base, integrated to the group, form the list. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection
namespace FundamentalList
open ToralCartan UnitaryIntegration LieModule

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable (U : CompactLie) [SimplyConnectedSpace U.G] (T : Subgroup U.G)
  [hT : Fact (IsMaximalTorus T)]

local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] LeftInvariantDerivation (model U.E) U.G

instance finDim : FiniteDimensional ℝ 𝔲 :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

instance killing : IsKilling ℂ LC := (isKilling_baseChange_iff ℝ ℂ 𝔲).mpr (CompactLie.isKilling U)

instance torusComm : IsMulCommutative T := hT.out.isTorus.isMulCommutative

instance torusCartan : (realTorus U T).IsCartanSubalgebra := torus_isCartan U T hT.out

local notation "HR" => realTorus U T
local notation "HC" => complexSub (realTorus U T)
local notation "PC" => IsKilling.rootSystem (complexSub (realTorus U T))

include hT in
theorem torus_closed : IsClosed (T : Set U.G) := hT.out.isTorus.isClosed

/-- Tangent coordinates on the Lie algebra of the torus. -/
def torusCoords : HR ≃ₗ[ℝ] subgroupLie U T where
  toFun x := ⟨(lieCoords U x.val : U.E), lieCoords_mem_subgroupLie U T (torus_closed U T) _ x.prop⟩
  map_add' x y := Subtype.ext ((lieCoords U).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((lieCoords U).map_smul c x.val)
  invFun u := ⟨(lieCoords U).symm u.val, (lieCoords_mem_subgroupLie_iff U T (torus_closed U T) _).mp
    (by
      have h : (lieCoords U ((lieCoords U).symm u.val) : U.E) = u.val :=
        (lieCoords U).apply_symm_apply u.val
      exact (congrArg (· ∈ subgroupLie U T) h).mpr u.prop)⟩
  left_inv x := Subtype.ext ((lieCoords U).symm_apply_apply x.val)
  right_inv u := Subtype.ext ((lieCoords U).apply_symm_apply u.val)

theorem torusCoords_coe (x : HR) : (torusCoords U T x : U.E) = lieCoords U x.val := by
  rfl

/-- The real torus Lie algebra inside the complexified Cartan subalgebra. -/
def tR : subgroupLie U T →ₗ[ℝ] HC := (torusReal HR).comp (torusCoords U T).symm.toLinearMap

theorem tR_torusCoords (x : HR) : tR U T (torusCoords U T x) = torusReal HR x := by
  simp [tR]

/-- A complex linear form on the Cartan subalgebra restricts to `i` times a real weight. -/
def Complexifies (χ : Dual ℂ HC) (α : TorusWeight U T) : Prop :=
  ∀ u, χ (tR U T u) = Complex.I * (α u : ℂ)

variable {U T}

theorem Complexifies.real {χ : Dual ℂ HC} {α : TorusWeight U T} (h : Complexifies U T χ α)
    (x : HR) : χ (torusReal HR x) = Complex.I * (α (torusCoords U T x) : ℂ) := by
  rw [← h, tR_torusCoords]

theorem Complexifies.left_unique {χ χ' : Dual ℂ HC} {α : TorusWeight U T}
    (h : Complexifies U T χ α) (h' : Complexifies U T χ' α) : χ = χ' := by
  apply sub_eq_zero.mp
  apply form_zero HR
  intro x
  rw [LinearMap.sub_apply, h.real, h'.real, sub_self]

theorem Complexifies.right_unique {χ : Dual ℂ HC} {α α' : TorusWeight U T}
    (h : Complexifies U T χ α) (h' : Complexifies U T χ α') : α = α' := by
  ext u
  have := (h u).symm.trans (h' u)
  simpa using this

theorem Complexifies.add {χ χ' : Dual ℂ HC} {α α' : TorusWeight U T}
    (h : Complexifies U T χ α) (h' : Complexifies U T χ' α') :
    Complexifies U T (χ + χ') (α + α') := fun u => by
  rw [LinearMap.add_apply, h u, h' u, LinearMap.add_apply]; push_cast; ring

theorem Complexifies.sub {χ χ' : Dual ℂ HC} {α α' : TorusWeight U T}
    (h : Complexifies U T χ α) (h' : Complexifies U T χ' α') :
    Complexifies U T (χ - χ') (α - α') := fun u => by
  rw [LinearMap.sub_apply, h u, h' u, LinearMap.sub_apply]; push_cast; ring

theorem Complexifies.zero : Complexifies U T 0 0 := fun u => by simp

theorem Complexifies.nsmul {χ : Dual ℂ HC} {α : TorusWeight U T}
    (h : Complexifies U T χ α) (n : ℕ) : Complexifies U T (n • χ) (n • α) := fun u => by
  rw [LinearMap.smul_apply, h u, LinearMap.smul_apply]; simp; ring

variable (U T)

/-- Every real weight is the restriction of a complex linear form. -/
theorem exists_complexifies (α : TorusWeight U T) : ∃ χ : Dual ℂ HC, Complexifies U T χ α := by
  obtain ⟨B, hs, hp, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  have hi := lieInvariant_of_isInvariantForm hAd
  let β : Dual ℝ HR := α ∘ₗ (torusCoords U T).toLinearMap
  obtain ⟨a, ha⟩ := (turns_bijective HR B hs hp hi).2 β
  refine ⟨(((2 * Real.pi)⁻¹ : ℝ) : ℂ) • a.val, fun u => ?_⟩
  have h1 := realSpan_imaginary HR B hs hp hi a ((torusCoords U T).symm u)
  have h2 := LinearMap.congr_fun ha ((torusCoords U T).symm u)
  simp only [turns, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, Complex.imLm_coe, LinearMap.coe_restrictScalars, smul_eq_mul, β,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
  change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * a.val (torusReal HR ((torusCoords U T).symm u)) = _
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, h1]; simp
  · rw [Complex.im_ofReal_mul, h2]; simp

/-- The real weight of a complex root. -/
theorem exists_realRoot (i : (complexSub HR).root) :
    ∃ α : TorusWeight U T, Complexifies U T ((PC).root i) α := by
  obtain ⟨B, hs, hp, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  have hi := lieInvariant_of_isInvariantForm hAd
  refine ⟨Complex.imLm ∘ₗ (((PC).root i).restrictScalars ℝ) ∘ₗ tR U T, fun u => ?_⟩
  have h1 := root_realPart_zero HR B hs hp hi i ((torusCoords U T).symm u)
  apply Complex.ext
  · simpa [tR] using h1
  · simp

def realRoot (i : (complexSub HR).root) : TorusWeight U T := (exists_realRoot U T i).choose

theorem realRoot_spec (i : (complexSub HR).root) :
    Complexifies U T ((PC).root i) (realRoot U T i) := (exists_realRoot U T i).choose_spec

theorem realRoot_injective : Function.Injective (realRoot U T) := fun i j h =>
  (PC).root.injective ((realRoot_spec U T i).left_unique (h ▸ realRoot_spec U T j))

/-- A vector on which the real torus acts through the restriction of `χ` is a weight vector. -/
theorem mem_genWeightSpace_of_real {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule LC M]
    [LieModule ℂ LC M] (χ : Dual ℂ HC) (m : M)
    (h : ∀ x : HR, ⁅((1 : ℂ) ⊗ₜ[ℝ] x.val : LC), m⁆ = χ (torusReal HR x) • m) :
    m ∈ genWeightSpace M (χ : HC → ℂ) := by
  apply weightSpace_le_genWeightSpace
  rw [mem_weightSpace]
  intro z
  obtain ⟨hr, hi⟩ := (mem_complexSub HR z.val).mp z.prop
  let a : HR := ⟨_, hr⟩
  let b : HR := ⟨_, hi⟩
  have he : torusReal HR a + Complex.I • torusReal HR b = z := by
    apply Subtype.ext
    change 1 ⊗ₜ[ℝ] a.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b.val) = z.val
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact one_tmul_realPart_add_I_tmul_imaginaryPart _ z.val
  have hz : (z : LC) = (1 : ℂ) ⊗ₜ[ℝ] a.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b.val) := by
    rw [← he]; rfl
  change ⁅(z : LC), m⁆ = _
  rw [hz, add_lie, smul_lie, h, h, ← he, map_add, map_smul, add_smul, smul_eq_mul, mul_smul]

theorem rotation_aux (x a b : 𝔲) (r : ℝ) :
    ⁅((1 : ℂ) ⊗ₜ[ℝ] x : LC), (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b⁆ =
        (Complex.I * (r : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) ↔
      groupBracket U (lieCoords U x) (lieCoords U b) = r • (lieCoords U a : U.E) ∧
        groupBracket U (lieCoords U x) (lieCoords U a) = -r • (lieCoords U b : U.E) := by
  have hb : groupBracket U (lieCoords U x) (lieCoords U b) = lieCoords U ⁅x, b⁆ :=
    ((lieCoords U).map_lie x b).symm
  have ha : groupBracket U (lieCoords U x) (lieCoords U a) = lieCoords U ⁅x, a⁆ :=
    ((lieCoords U).map_lie x a).symm
  have e1 : (r • (lieCoords U a : U.E)) = lieCoords U (r • a) := ((lieCoords U).map_smul r a).symm
  have e2 : (-r • (lieCoords U b : U.E)) = lieCoords U (-r • b) :=
    ((lieCoords U).map_smul (-r) b).symm
  have key : ⁅((1 : ℂ) ⊗ₜ[ℝ] x : LC), (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b⁆ =
        (Complex.I * (r : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) ↔
      ⁅x, a⁆ = -r • b ∧ ⁅x, b⁆ = r • a := by
    rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] x : LC) ((1 : ℂ) ⊗ₜ[ℝ] a : LC) (Complex.I ⊗ₜ[ℝ] b),
      LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul, smul_one_tmul_add_I_tmul,
      one_tmul_add_I_tmul_inj]
    simp
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hb.trans ((congrArg (lieCoords U) h2).trans e1.symm),
      ha.trans ((congrArg (lieCoords U) h1).trans e2.symm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(lieCoords U).injective (ha.symm.trans (h2.trans e2)),
      (lieCoords U).injective (hb.symm.trans (h1.trans e1))⟩

theorem lieCoords_torusCoords_symm (u : subgroupLie U T) :
    (lieCoords U ((torusCoords U T).symm u).val : U.E) = u.val := by
  rw [← torusCoords_coe, LinearEquiv.apply_symm_apply]

variable {U T} in
theorem rotation_iff {χ : Dual ℂ HC} {α : TorusWeight U T} (h : Complexifies U T χ α) (a b : 𝔲) :
    IsRotationPair α (lieCoords U b : U.E) (lieCoords U a) ↔
      ∀ x : HR, ⁅((1 : ℂ) ⊗ₜ[ℝ] x.val : LC), (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b⁆ =
        χ (torusReal HR x) • ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) := by
  constructor
  · intro hr x
    rw [h.real, rotation_aux]
    exact hr (torusCoords U T x)
  · intro hx u
    have := hx ((torusCoords U T).symm u)
    rw [h.real, rotation_aux, LinearEquiv.apply_symm_apply, lieCoords_torusCoords_symm] at this
    exact this

theorem groupBracket_zero (u : U.E) : groupBracket U u 0 = 0 :=
  lie_zero (L := GroupLieAlgebra (model U.E) U.G) (M := GroupLieAlgebra (model U.E) U.G) u

theorem realRoot_ne_zero (i : (complexSub HR).root) : realRoot U T i ≠ 0 := fun h =>
  (PC).ne_zero i ((realRoot_spec U T i).left_unique (h ▸ Complexifies.zero))

/-- A root vector of a complex root, in real coordinates. -/
theorem exists_root_frame (i : (complexSub HR).root) :
    ∃ a b : 𝔲, ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b : LC) ∈ rootSpace HC i.val ∧
      IsRotationPair (realRoot U T i) (lieCoords U b : U.E) (lieCoords U a) ∧ b ≠ 0 := by
  obtain ⟨z, hz, hn⟩ := i.val.exists_ne_zero
  obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul z
  have hrot := (rotation_iff (realRoot_spec U T i) a b).mpr
    (fun x => IsKilling.lie_eq_smul_of_mem_rootSpace hz (torusReal HR x))
  refine ⟨a, b, hz, hrot, ?_⟩
  rintro rfl
  obtain ⟨u, hu⟩ : ∃ u, realRoot U T i u ≠ 0 := by
    by_contra! h
    exact realRoot_ne_zero U T i (LinearMap.ext h)
  have h1 := (hrot u).1
  rw [map_zero] at h1
  have h2 : realRoot U T i u • (lieCoords U a : U.E) = 0 := h1.symm.trans (groupBracket_zero U _)
  have h3 : (lieCoords U a : U.E) = 0 := (smul_eq_zero.mp h2).resolve_left hu
  have h4 : a = 0 := (lieCoords U).injective (h3.trans (map_zero (lieCoords U)).symm)
  exact hn (by simp [h4])

theorem realRoot_mem (i : (complexSub HR).root) : realRoot U T i ∈ adjointRoots U T ⊤ := by
  obtain ⟨a, b, -, hrot, hb⟩ := exists_root_frame U T i
  exact ⟨realRoot_ne_zero U T i, lieCoords U b, trivial, lieCoords U a, trivial,
    fun h => hb ((lieCoords U).injective (h.trans (map_zero (lieCoords U)).symm)), hrot⟩

theorem exists_realRoot_eq (α : TorusWeight U T) (hα : α ∈ adjointRoots U T ⊤) :
    ∃ i, realRoot U T i = α := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := hα
  obtain ⟨χ, hχ⟩ := exists_complexifies U T α
  let a := (lieCoords U).symm y
  let b := (lieCoords U).symm x
  have ea : (lieCoords U a : U.E) = y := (lieCoords U).apply_symm_apply y
  have eb : (lieCoords U b : U.E) = x := (lieCoords U).apply_symm_apply x
  have hrot : IsRotationPair α (lieCoords U b : U.E) (lieCoords U a) := by
    rw [ea, eb]; exact hxy
  have hz := mem_genWeightSpace_of_real U T χ _ ((rotation_iff hχ a b).mp hrot)
  have hzn : ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b : LC) ≠ 0 := by
    intro h0
    have h1 := (one_tmul_add_I_tmul_inj (w₁' := (0 : 𝔲)) (w₂' := (0 : 𝔲))).mp (by simpa using h0)
    exact hx (eb.symm.trans ((congrArg (lieCoords U) h1.2).trans (map_zero (lieCoords U))))
  let w : Weight ℂ HC LC := ⟨χ, fun hbot => hzn (by rw [hbot] at hz; exact hz)⟩
  have hw : w.IsNonZero := by
    intro h0
    have h1 : χ = 0 := LinearMap.ext fun z => congrFun h0 z
    exact hne (hχ.right_unique (h1 ▸ Complexifies.zero))
  refine ⟨⟨w, by simpa [LieSubalgebra.root] using hw⟩, ?_⟩
  refine (realRoot_spec U T _).right_unique ?_
  have h2 : (PC).root ⟨w, by simpa [LieSubalgebra.root] using hw⟩ = χ := LinearMap.ext fun z => rfl
  rw [h2]; exact hχ

section Base
open Function IsAddIndecomposable Set Submodule

set_option backward.isDefEq.respectTransparency.types false in
/-- The base of a complex crystallographic root system cut out by a real functional is linearly
independent over `ℂ` (Mathlib proves this for rational functionals). -/
theorem linearIndepOn_root_baseOf_real {ι M N : Type*} [Finite ι] [AddCommGroup M]
    [AddCommGroup N] [Module ℂ M] [Module ℂ N] [Module ℝ M] [IsScalarTower ℝ ℂ M] [Module ℝ N]
    [IsScalarTower ℝ ℂ N] (P : RootPairing ι ℂ M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsValuedIn ℝ] (f : Dual ℝ M) (hf : ∀ i, f (P.root i) ≠ 0) :
    LinearIndepOn ℂ P.root (baseOf P.root (f : M →+ ℝ)) := by
  let := P.indexNeg
  have : Fintype (baseOf P.root (f : M →+ ℝ)) := Fintype.ofFinite _
  let v (i : baseOf P.root (f : M →+ ℝ)) : P.rootSpan ℝ := P.rootSpanMem ℝ i
  change LinearIndependent ℂ ((P.rootSpan ℝ).subtype ∘ v)
  have h_span : span ℝ (range v) = ⊤ := by
    suffices span ℝ (range v) = span ℝ (range (P.rootSpanMem ℝ)) by
      rw [this, eq_top_iff, ← (P.rootSpan ℝ).subtype.map_le_map_iff' (by simp), map_span,
        ← image_univ, ← image_comp]
      simp
    apply le_antisymm (span_mono fun x i ↦ by aesop) (span_le.mpr ?_)
    rintro - ⟨i, rfl⟩
    suffices (P.rootSpanMem ℝ i : M) ∈ span ℝ (P.root '' baseOf P.root (f : M →+ ℝ)) by
      rw [← (injective_subtype (P.rootSpan ℝ)).mem_set_image, ← map_coe, SetLike.mem_coe, map_span,
        ← image_univ, ← image_comp]
      convert! this
      aesop
    rw [← span_span_of_tower ℤ, ← Submodule.coe_toAddSubgroup, span_int_eq_addSubgroupClosure,
      AddSubgroup.closure_image_isAddIndecomposable_baseOf P.root (by simp) (f : M →+ ℝ)
        (by simpa)]
    exact subset_span <| AddSubgroup.subset_closure <| by simp
  have h_card : Nat.card (baseOf P.root (f : M →+ ℝ)) = finrank ℂ M := by
    let b : Basis (baseOf P.root (f : M →+ ℝ)) ℝ (P.rootSpan ℝ) := by
      have this : LinearIndependent ℝ v :=
        .of_comp (P.rootSpan ℝ).subtype <| P.linearIndepOn_root_baseOf' f hf
      exact Basis.mk this (by rw [h_span])
    rw [← RootPairing.finrank_rootSpanIn ℝ P, finrank_eq_nat_card_basis b]
  replace h_span : span ℂ (range <| (P.rootSpan ℝ).subtype ∘ v) = ⊤ := by
    rw [range_comp, ← span_span_of_tower ℝ, span_image, h_span]
    simp
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h_span, finrank_top, ← h_card,
    Fintype.card_eq_nat_card]

end Base

section Chamber
variable (u₀ : subgroupLie U T)

/-- The real functional on complex linear forms measuring the rotation speed at `u₀`. -/
def height : Dual ℝ (Dual ℂ HC) where
  toFun χ := (χ (tR U T u₀)).im
  map_add' χ χ' := by simp
  map_smul' c χ := by simp

theorem height_root (i : (complexSub HR).root) :
    height U T u₀ ((PC).root i) = realRoot U T i u₀ := by
  change (((PC).root i) (tR U T u₀)).im = _
  rw [realRoot_spec U T i u₀]; simp

/-- The positive real roots at `u₀`. -/
def positiveReal : Set (TorusWeight U T) := {α ∈ adjointRoots U T ⊤ | 0 < α u₀}

/-- The indecomposable positive real roots at `u₀`. -/
def simpleReal : Set (TorusWeight U T) :=
  {α ∈ positiveReal U T u₀ | ¬ ∃ β ∈ positiveReal U T u₀, ∃ γ ∈ positiveReal U T u₀, α = β + γ}

omit [SimplyConnectedSpace U.G] hT in
theorem simpleReal_subset {α : TorusWeight U T} (h : α ∈ simpleReal U T u₀) :
    α ∈ adjointRoots U T ⊤ := h.1.1

/-- The indices of the simple complex roots at `u₀`. -/
def simpleSet : Set (complexSub HR).root :=
  IsAddIndecomposable.baseOf (PC).root (height U T u₀ : Dual ℂ HC →+ ℝ)

theorem realRoot_mem_positive_iff (i : (complexSub HR).root) :
    realRoot U T i ∈ positiveReal U T u₀ ↔ 0 < height U T u₀ ((PC).root i) := by
  rw [height_root]
  exact ⟨fun h => h.2, fun h => ⟨realRoot_mem U T i, h⟩⟩

theorem realRoot_mem_simple_iff (i : (complexSub HR).root) :
    realRoot U T i ∈ simpleReal U T u₀ ↔ i ∈ simpleSet U T u₀ := by
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨(realRoot_mem_positive_iff U T u₀ i).mp hp, fun j hj k hk hijk => ?_⟩
    exfalso
    refine hn ⟨_, (realRoot_mem_positive_iff U T u₀ j).mpr hj, _,
      (realRoot_mem_positive_iff U T u₀ k).mpr hk, ?_⟩
    exact (realRoot_spec U T i).right_unique
      (hijk ▸ (realRoot_spec U T j).add (realRoot_spec U T k))
  · rintro ⟨hp, hn⟩
    refine ⟨(realRoot_mem_positive_iff U T u₀ i).mpr hp, ?_⟩
    rintro ⟨β, hβ, γ, hγ, he⟩
    obtain ⟨j, rfl⟩ := exists_realRoot_eq U T β hβ.1
    obtain ⟨k, rfl⟩ := exists_realRoot_eq U T γ hγ.1
    have h := hn j ((realRoot_mem_positive_iff U T u₀ j).mp hβ)
      k ((realRoot_mem_positive_iff U T u₀ k).mp hγ)
      ((realRoot_spec U T i).left_unique
        (he ▸ (realRoot_spec U T j).add (realRoot_spec U T k)))
    rcases h with h | h
    · exact (PC).ne_zero j h
    · exact (PC).ne_zero k h

instance valuedReal : (PC).IsValuedIn ℝ := RootPairing.IsValuedIn.trans PC ℝ ℤ

variable (hreg : ∀ α ∈ adjointRoots U T ⊤, α u₀ ≠ 0)
include hreg

theorem height_ne_zero (i : (complexSub HR).root) : height U T u₀ ((PC).root i) ≠ 0 := by
  rw [height_root]; exact hreg _ (realRoot_mem U T i)

/-- The base of the complex root system whose positive roots rotate positively at `u₀`. -/
def adaptedBase : (PC).Base :=
  letI := (PC).indexNeg
  RootPairing.Base.mk' PC (simpleSet U T u₀)
    (linearIndepOn_root_baseOf_real PC (height U T u₀) (height_ne_zero U T u₀ hreg))
    (fun i => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf (PC).root
      (height U T u₀ : Dual ℂ HC →+ ℝ) i (height_ne_zero U T u₀ hreg i)
      (((PC).root_reflectionPerm i i).trans ((PC).reflection_apply_self i)))

theorem mem_adaptedBase_support (i : (complexSub HR).root) :
    i ∈ (adaptedBase U T u₀ hreg).support ↔ i ∈ simpleSet U T u₀ := by
  simp [adaptedBase, RootPairing.Base.mk']

end Chamber

section Coroot

variable {U T} in
theorem Complexifies.neg {χ : Dual ℂ HC} {α : TorusWeight U T} (h : Complexifies U T χ α) :
    Complexifies U T (-χ) (-α) := fun u => by
  rw [LinearMap.neg_apply, h u, LinearMap.neg_apply]; push_cast; ring

theorem groupBracket_neg (u x : U.E) : groupBracket U u (-x) = -groupBracket U u x :=
  lie_neg (L := GroupLieAlgebra (model U.E) U.G) (M := GroupLieAlgebra (model U.E) U.G) u x

variable {U T} in
theorem rotation_conj {α : TorusWeight U T} {x y : U.E} (h : IsRotationPair α x y) :
    IsRotationPair (-α) (-x) y := fun u => by
  refine ⟨?_, ?_⟩
  · rw [groupBracket_neg, (h u).1, LinearMap.neg_apply, neg_smul]
  · rw [(h u).2, LinearMap.neg_apply, neg_neg, smul_neg, neg_smul]

theorem conj_bracket (a b : 𝔲) :
    ⁅((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b : LC), (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (-b)⁆ =
      (2 * Complex.I) ⊗ₜ[ℝ] ⁅b, a⁆ := by
  have h1 : ⁅a, -b⁆ = ⁅b, a⁆ := by rw [lie_neg, lie_skew]
  have h2 : ⁅b, -b⁆ = 0 := by rw [lie_neg, lie_self, neg_zero]
  rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b : LC) ((1 : ℂ) ⊗ₜ[ℝ] a : LC)
      (Complex.I ⊗ₜ[ℝ] (-b)),
    add_lie ((1 : ℂ) ⊗ₜ[ℝ] a : LC) (Complex.I ⊗ₜ[ℝ] b : LC) ((1 : ℂ) ⊗ₜ[ℝ] a : LC),
    add_lie ((1 : ℂ) ⊗ₜ[ℝ] a : LC) (Complex.I ⊗ₜ[ℝ] b : LC) (Complex.I ⊗ₜ[ℝ] (-b) : LC),
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    h1, h2, lie_self, tmul_zero, tmul_zero, zero_add, add_zero, mul_one, one_mul, ← add_tmul,
    two_mul]

/-- The real coroot of a complex root: `i` times the complex coroot lies in the real torus, and
is an oriented coroot of the corresponding real root. -/
theorem exists_realCoroot (i : (complexSub HR).root) :
    ∃ h : subgroupLie U T, tR U T h = Complex.I • (PC).coroot i ∧ IsCoroot (realRoot U T i) h := by
  obtain ⟨a, b, hz, hrot, hb⟩ := exists_root_frame U T i
  have hα : i.val.IsNonZero := (Finset.mem_filter.mp i.prop).2
  have hα' : (-i.val).IsNonZero := by simpa using hα
  have hrot' : IsRotationPair (-realRoot U T i) (lieCoords U (-b) : U.E) (lieCoords U a) := by
    have e : (lieCoords U (-b) : U.E) = -(lieCoords U b : U.E) := map_neg (lieCoords U) b
    rw [e]; exact rotation_conj hrot
  have hz' : ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (-b) : LC) ∈ rootSpace HC (-i.val) :=
    mem_genWeightSpace_of_real U T (-(PC).root i) _
      ((rotation_iff (realRoot_spec U T i).neg a (-b)).mp hrot')
  have hne : ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b : LC) ≠ 0 := fun h0 =>
    hb ((one_tmul_add_I_tmul_inj (w₁' := (0 : 𝔲)) (w₂' := (0 : 𝔲))).mp (by simpa using h0)).2
  have hne' : ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (-b) : LC) ≠ 0 := fun h0 =>
    hb (neg_eq_zero.mp
      ((one_tmul_add_I_tmul_inj (w₁' := (0 : 𝔲)) (w₂' := (0 : 𝔲))).mp (by simpa using h0)).2)
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hh := ht.h_eq_coroot hα he hf
  obtain ⟨c₁, hc₁⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨e, he⟩ : rootSpace HC i.val)
    (by simp [ht.e_ne_zero])).mp (IsKilling.finrank_rootSpace_eq_one i.val hα) ⟨_, hz⟩
  obtain ⟨c₂, hc₂⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨f, hf⟩ : rootSpace HC (-i.val))
    (by simp [ht.f_ne_zero])).mp (IsKilling.finrank_rootSpace_eq_one (-i.val) hα') ⟨_, hz'⟩
  replace hc₁ : c₁ • e = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := congrArg Subtype.val hc₁
  replace hc₂ : c₂ • f = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (-b) := congrArg Subtype.val hc₂
  have hc₁0 : c₁ ≠ 0 := fun h0 => hne (by rw [← hc₁, h0, zero_smul])
  have hc₂0 : c₂ ≠ 0 := fun h0 => hne' (by rw [← hc₂, h0, zero_smul])
  have hbr : (2 * Complex.I) ⊗ₜ[ℝ] ⁅b, a⁆ = (c₁ * c₂) • ((IsKilling.coroot i.val : HC) : LC) := by
    rw [← conj_bracket, ← hc₁, ← hc₂, smul_lie c₁ e (c₂ • f), lie_smul c₂ e f, ht.lie_e_f, hh,
      smul_smul]
  let d : ℂ := (2 * Complex.I)⁻¹ * (c₁ * c₂)
  have hd0 : d ≠ 0 := mul_ne_zero (inv_ne_zero (by simp)) (mul_ne_zero hc₁0 hc₂0)
  have h1 : ((1 : ℂ) ⊗ₜ[ℝ] ⁅b, a⁆ : LC) = d • ((IsKilling.coroot i.val : HC) : LC) := by
    have e2 : ((2 * Complex.I) ⊗ₜ[ℝ] ⁅b, a⁆ : LC) = (2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] ⁅b, a⁆) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← smul_smul, ← hbr, e2, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  have hw : ⁅b, a⁆ ∈ HR := by
    have h2 := ((mem_complexSub HR _).mp
      (h1 ▸ (complexSub HR).smul_mem d (IsKilling.coroot i.val).prop)).1
    simpa using h2
  let W : HR := ⟨⁅b, a⁆, hw⟩
  have hW : torusReal HR W = d • IsKilling.coroot i.val := Subtype.ext h1
  let r : ℝ := realRoot U T i (torusCoords U T W)
  have h3 : d * 2 = Complex.I * (r : ℂ) := by
    have h4 := (realRoot_spec U T i).real W
    rw [hW, map_smul, smul_eq_mul] at h4
    rw [← h4]
    congr 1
    exact (IsKilling.root_apply_coroot hα).symm
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at h3
    exact hd0 (by simpa using h3)
  have hd : d = Complex.I * (r : ℂ) / 2 := by rw [← h3]; ring
  refine ⟨(2 / r) • torusCoords U T W, ?_, ?_, lieCoords U b, lieCoords U a, hrot, 2 / r, ?_⟩
  · have e3 : (2 / r : ℝ) • (d • IsKilling.coroot i.val) =
        ((2 / r : ℝ) : ℂ) • (d • IsKilling.coroot i.val) := by
      exact (Complex.coe_smul _ _).symm
    rw [map_smul, tR_torusCoords, hW, e3, smul_smul, hd]
    congr 1
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
    push_cast; field_simp
  · rw [map_smul, smul_eq_mul]
    change (2 / r) * r = 2
    field_simp
  · change (2 / r) • (lieCoords U ⁅b, a⁆ : U.E) = _
    congr 1
    exact (lieCoords U).map_lie b a

end Coroot

section Representations

omit [SimplyConnectedSpace U.G] in
/-- Eigenvalues of the differential of a unitary representation are purely imaginary. -/
theorem eigen_re_zero (ρ : UnitaryRep U) (u : U.E) (v : ρ.V) (hv : v ≠ 0) (m : ℂ)
    (h : repD ρ u v = m • v) : m.re = 0 := by
  have h1 := act_exp_eigen ρ u v m h
  have h2 := ρ.unitary (mulInvariantExp (I := model U.E) (G := U.G) u) v v
  rw [h1, inner_smul_left, inner_smul_right, ← mul_assoc] at h2
  have h3 : (inner ℂ v v : ℂ) ≠ 0 := inner_self_ne_zero.mpr hv
  have h4 : (starRingEnd ℂ) (Complex.exp m) * Complex.exp m = 1 :=
    mul_right_cancel₀ h3 (h2.trans (one_mul _).symm)
  have h5 : ‖Complex.exp m‖ ^ 2 = 1 := by
    have := congrArg Complex.re h4
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at this
    exact this
  have h6 : ‖Complex.exp m‖ = 1 := by
    have h7 : (0 : ℝ) ≤ ‖Complex.exp m‖ := norm_nonneg _
    nlinarith
  rw [Complex.norm_exp] at h6
  exact Real.exp_eq_one_iff _ |>.mp h6

variable {U T} in
theorem Complexifies.sum {ι : Type*} (s : Finset ι) (χ : ι → Dual ℂ HC) (α : ι → TorusWeight U T)
    (h : ∀ k ∈ s, Complexifies U T (χ k) (α k)) :
    Complexifies U T (∑ k ∈ s, χ k) (∑ k ∈ s, α k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Complexifies.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem differential_eq_repD (ρ : UnitaryRep U) (x : 𝔲) :
    differential U ρ x = repD ρ (lieCoords U x : U.E) := rfl

/-- The integrated irreducible module of a dominant integral weight: its highest weight restricts
to `i` times a real weight, and all its real torus weights lie below it. -/
theorem exists_rep_of_dominant (b : (PC).Base) (lam : Dual ℂ HC) (hd : IsDominantIntegral b lam) :
    ∃ (ρ : UnitaryRep U) (v : ρ.V), GroupIrreducible U ρ ∧ v ≠ 0 ∧
      ∃ μ : TorusWeight U T, Complexifies U T lam μ ∧
        (∀ u : subgroupLie U T, repD ρ u.val v = (Complex.I * (μ u : ℂ)) • v) ∧
        ∀ ν ∈ repWeights T ρ, ∃ f : (complexSub HR).root → ℕ,
          μ - ν = ∑ k ∈ b.support, f k • realRoot U T k := by
  obtain ⟨ρ, e, hirr, hdiff, v, hv0, hv⟩ := dominant_rep U (complexSub HR) b lam hd
  have hvu (u : subgroupLie U T) : repD ρ u.val v = lam (tR U T u) • v := by
    have := hv ((torusCoords U T).symm u).val (tR U T u) rfl
    rw [differential_eq_repD, lieCoords_torusCoords_symm] at this
    exact this
  let μ : TorusWeight U T := Complex.imLm ∘ₗ (lam.restrictScalars ℝ) ∘ₗ tR U T
  have hμ : Complexifies U T lam μ := fun u => by
    apply Complex.ext
    · simpa using eigen_re_zero U ρ u.val v hv0 _ (hvu u)
    · simp [μ]
  refine ⟨ρ, v, hirr, hv0, μ, hμ, fun u => by rw [hvu, hμ u], ?_⟩
  rintro ν ⟨w, hw0, hw⟩
  obtain ⟨χ, hχ⟩ := exists_complexifies U T ν
  have hm : e.symm w ∈ genWeightSpace (irreducibleQuotient b lam) (χ : HC → ℂ) := by
    apply mem_genWeightSpace_of_real
    intro x
    apply e.injective
    rw [← hdiff, e.apply_symm_apply, map_smul, e.apply_symm_apply, hχ.real, differential_eq_repD]
    exact hw (torusCoords U T x)
  have hne : genWeightSpace (irreducibleQuotient b lam) (χ : HC → ℂ) ≠ ⊥ := fun hbot =>
    hw0 (by
      rw [hbot] at hm
      simpa using hm)
  have hcone := sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_irreducibleQuotientGenerator b lam)
    (lieSpan_irreducibleQuotientGenerator_eq_top b lam) hne
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone (PC) b).mp hcone
  refine ⟨f, (hμ.sub hχ).right_unique ?_⟩
  rw [hf]
  exact Complexifies.sum _ _ _ fun k _ => (realRoot_spec U T k).nsmul (f k)

open scoped Classical in
theorem coord_coroot (b : (PC).Base) (i j : b.support) :
    b.toCoweightBasis.coord i ((PC).coroot j.val) = if j = i then 1 else 0 := by
  rw [← b.toCoweightBasis_apply j, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

end Representations

end FundamentalList

open FundamentalList UnitaryIntegration in
/-- Fundamental representations of `H` adapted to the torus `T` and the point `u₀` of its Lie
algebra: an enumeration of the indecomposable positive roots, their oriented coroots, and for
each index an irreducible unitary representation with a highest weight vector whose weight is
dual to the coroots. All torus weights lie below the highest one by a sum of simple roots. -/
structure FundamentalData (H : CompactLie) (T : Subgroup H.G) (u₀ : subgroupLie H T) where
  rank : ℕ
  rep : Fin rank → UnitaryRep H
  root : Fin rank → TorusWeight H T
  coroot : Fin rank → subgroupLie H T
  weight : Fin rank → TorusWeight H T
  vector : (i : Fin rank) → (rep i).V
  root_injective : Function.Injective root
  root_mem : ∀ j, root j ∈ simpleReal H T u₀
  root_surjective : ∀ α ∈ simpleReal H T u₀, ∃ j, root j = α
  isCoroot : ∀ j, IsCoroot (root j) (coroot j)
  irreducible : ∀ i (W : Submodule ℂ (rep i).V),
    (∀ g, ∀ v ∈ W, (rep i).act g v ∈ W) → W = ⊥ ∨ W = ⊤
  vector_ne : ∀ i, vector i ≠ 0
  vector_eq : ∀ i (u : subgroupLie H T),
    repD (rep i) u.val (vector i) = (Complex.I * (weight i u : ℂ)) • vector i
  weight_coroot : ∀ i j, weight i (coroot j) = if i = j then 1 else 0
  weight_sub : ∀ i, ∀ ν ∈ repWeights T (rep i), ∃ f : Fin rank → ℕ,
    weight i - ν = ∑ k, f k • root k

namespace FundamentalData
open FundamentalList
variable {H : CompactLie} {T : Subgroup H.G} {u₀ : subgroupLie H T} (d : FundamentalData H T u₀)

theorem weight_mem (i : Fin d.rank) : d.weight i ∈ repWeights T (d.rep i) :=
  ⟨d.vector i, d.vector_ne i, d.vector_eq i⟩

theorem root_pos (j : Fin d.rank) : 0 < d.root j u₀ := (d.root_mem j).1.2

theorem weight_top (i : Fin d.rank) (ν : TorusWeight H T) (hν : ν ∈ repWeights T (d.rep i)) :
    ν u₀ ≤ d.weight i u₀ := by
  obtain ⟨f, hf⟩ := d.weight_sub i ν hν
  have h := LinearMap.congr_fun hf u₀
  rw [LinearMap.sub_apply, LinearMap.sum_apply] at h
  have hs : 0 ≤ ∑ k, (f k • d.root k) u₀ := Finset.sum_nonneg fun k _ => by
    rw [LinearMap.smul_apply]
    exact nsmul_nonneg (d.root_pos k).le _
  linarith

/-- The representations of a fundamental datum form an ordered fundamental list. -/
theorem isOrderedFundamental (hmax : Maximal (fun S : Subgroup H.G =>
      IsCompact (S : Set H.G) ∧ IsConnected (S : Set H.G) ∧ IsMulCommutative S) T)
    (hreg : ∀ α ∈ adjointRoots H T ⊤, α u₀ ≠ 0) :
    IsOrderedFundamental H (List.ofFn d.rep) := by
  have hlen : (List.ofFn d.rep).length = d.rank := List.length_ofFn
  refine ⟨T, hmax, u₀, hreg,
    (finCongr hlen).trans (Equiv.ofBijective (fun j => (⟨d.root j, d.root_mem j⟩ : simpleReal H T u₀))
      ⟨fun i j h => d.root_injective (congrArg Subtype.val h), fun α => ?_⟩),
    fun j => d.coroot (Fin.cast hlen j), fun j => d.isCoroot _, fun i => ?_⟩
  · obtain ⟨j, hj⟩ := d.root_surjective α.val α.prop
    exact ⟨j, Subtype.ext hj⟩
  · have key : (List.ofFn d.rep).get i = d.rep (Fin.cast hlen i) := by rw [List.get_ofFn]
    suffices h : ∀ ρ : UnitaryRep H, ρ = d.rep (Fin.cast hlen i) →
        (∀ W : Submodule ℂ ρ.V, (∀ g, ∀ v ∈ W, ρ.act g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        ∃ μ ∈ repWeights T ρ, (∀ ν ∈ repWeights T ρ, ν u₀ ≤ μ u₀) ∧
          ∀ j : Fin (List.ofFn d.rep).length,
            μ (d.coroot (Fin.cast hlen j)) = if i = j then 1 else 0 from h _ key
    rintro ρ rfl
    refine ⟨d.irreducible _, d.weight (Fin.cast hlen i), d.weight_mem _, d.weight_top _,
      fun j => ?_⟩
    rw [d.weight_coroot]
    simp [Fin.ext_iff]

end FundamentalData

namespace FundamentalList

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

theorem sum_reindex {ι A : Type*} [AddCommMonoid A] (s : Finset ι) {n : ℕ} (e : Fin n ≃ s)
    (g : ι → A) : ∑ k ∈ s, g k = ∑ k, g (e k).val := by
  rw [← Finset.sum_coe_sort s g]
  exact (Equiv.sum_comp e (fun k : s => g k.val)).symm

set_option maxHeartbeats 1600000 in
/-- A compact simply connected group has a fundamental datum for every maximal torus and every
regular point of its Lie algebra. -/
theorem exists_fundamentalData (U : CompactLie) [SimplyConnectedSpace U.G] (T : Subgroup U.G)
    (hT : IsMaximalTorus T) (u₀ : subgroupLie U T)
    (hreg : ∀ α ∈ adjointRoots U T ⊤, α u₀ ≠ 0) : Nonempty (FundamentalData U T u₀) := by
  classical
  have : Fact (IsMaximalTorus T) := ⟨hT⟩
  obtain ⟨b, hb⟩ : ∃ b : (IsKilling.rootSystem
      (ToralCartan.complexSub (ToralCartan.realTorus U T))).Base,
      ∀ i, i ∈ b.support ↔ i ∈ simpleSet U T u₀ :=
    ⟨adaptedBase U T u₀ hreg, mem_adaptedBase_support U T u₀ hreg⟩
  obtain ⟨eq⟩ : Nonempty (Fin b.support.card ≃ b.support) := ⟨b.support.equivFin.symm⟩
  have hrep (j : Fin b.support.card) := exists_rep_of_dominant U T b
    (b.toCoweightBasis.coord (eq j))
    (UnitaryIntegration.fundamental_dominant U (ToralCartan.complexSub (ToralCartan.realTorus U T)) b (eq j))
  have hco (j : Fin b.support.card) := exists_realCoroot U T (eq j).val
  choose ρ v hirr hv0 μ hμ hv hsub using hrep
  choose h hh hcor using hco
  have hwc : ∀ i j, μ i (h j) = if i = j then 1 else 0 := by
    intro i j
    have h1 := hμ i (h j)
    have h3 := coord_coroot U T b (eq i) (eq j)
    rw [hh j, LinearMap.map_smul, h3, smul_eq_mul] at h1
    have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
    by_cases hij : i = j
    · subst hij
      simpa using h2.symm
    · have hne : eq j ≠ eq i := fun h0 => hij (eq.injective h0).symm
      simpa [hij, hne] using h2.symm
  have hws : ∀ i, ∀ ν ∈ repWeights T (ρ i), ∃ f : Fin b.support.card → ℕ,
      μ i - ν = ∑ k, f k • realRoot U T (eq k).val := by
    intro i ν hν
    obtain ⟨f, hf⟩ := hsub i ν hν
    exact ⟨fun k => f (eq k).val, hf.trans (sum_reindex b.support eq _)⟩
  have hinj : Function.Injective fun j => realRoot U T (eq j).val := fun i j hij =>
    eq.injective (Subtype.ext (realRoot_injective U T hij))
  have hmem : ∀ j, realRoot U T (eq j).val ∈ simpleReal U T u₀ := fun j =>
    (realRoot_mem_simple_iff U T u₀ _).mpr ((hb _).mp (eq j).prop)
  have hsurj : ∀ α ∈ simpleReal U T u₀, ∃ j, realRoot U T (eq j).val = α := by
    intro α hα
    have hα' : α ∈ adjointRoots U T ⊤ := simpleReal_subset U T u₀ hα
    obtain ⟨i, hi⟩ := exists_realRoot_eq U T α hα'
    have hi' : i ∈ b.support := (hb i).mpr ((realRoot_mem_simple_iff U T u₀ i).mp (hi ▸ hα))
    exact ⟨eq.symm ⟨i, hi'⟩, by rw [Equiv.apply_symm_apply]; exact hi⟩
  exact ⟨{
    rank := b.support.card
    rep := ρ
    root := fun j => realRoot U T (eq j).val
    coroot := h
    weight := μ
    vector := v
    root_injective := hinj
    root_mem := hmem
    root_surjective := hsurj
    isCoroot := hcor
    irreducible := hirr
    vector_ne := hv0
    vector_eq := hv
    weight_coroot := hwc
    weight_sub := hws }⟩

end FundamentalList

variable {X : SymmetricSpace}

/-- Fundamental data of the group of a presentation, adapted to the ambient torus and the
chamber point. -/
theorem exists_fundamentalData (P : Presentation X) :
    Nonempty (FundamentalData P.group (ambientTorus P) (ambientChamberPoint P)) :=
  haveI : SimplyConnectedSpace P.group.G := P.simplyConnected
  FundamentalList.exists_fundamentalData P.group (ambientTorus P) (ambientTorus_isMaximalTorus P)
    (ambientChamberPoint P) (chamberPoint_regular_ambient P)

/-- The fundamental list realised by a fundamental datum of a presentation. -/
theorem FundamentalData.isOrderedFundamental_presentation (P : Presentation X)
    (d : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P)) :
    IsOrderedFundamental P.group (List.ofFn d.rep) :=
  d.isOrderedFundamental (ambientTorus_maximal P) (chamberPoint_regular_ambient P)

theorem exists_fundamental_list (P : Presentation X) :
    ∃ rs : List (UnitaryRep P.group), IsOrderedFundamental P.group rs := by
  obtain ⟨d⟩ := exists_fundamentalData P
  exact ⟨_, d.isOrderedFundamental_presentation P⟩

end CartanDetection

module
public import CartanDetection.Lib.CharacterForms
public import CartanDetection.Lib.FundamentalList
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.Algebra.Lie.InvariantForm.Positive
public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.Weights.Diagonalizable
public import CartanDetection.Lib.RealToralRoots
public import CartanDetection.Lib.CompactRootSpeed

/-! Highest weight modules of a compact reductive Lie algebra.

A finite-dimensional real Lie algebra `L` with a positive definite invariant form is reductive:
`L = 𝔷 ⊕ [L,L]` with `[L,L]` semisimple, and its complexification has nondegenerate Killing form.
A maximal abelian (self-centralizing) subalgebra `t` contains the centre, and `t ∩ [L,L]` is a
Cartan subalgebra of `[L,L]`. The irreducible highest weight module of `ℂ ⊗ [L,L]` for a dominant
integral weight, tensored with a unitary central character, is a module of `L`. -/
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
open LieAlgebra LieModule TensorProduct TauCeti Module
open scoped TensorProduct
namespace CartanDetection
namespace ReductiveModules

section Decomposition
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- A positive definite invariant form makes the radical central. -/
theorem hasCentralRadical_of_posDef (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L) : HasCentralRadical ℝ L :=
  B.hasCentralRadical_of_anisotropic hs.isRefl (fun x hx => by
    by_contra h
    exact (hp x h).ne' (by simpa using hx)) hi

variable [HasCentralRadical ℝ L]

local notation "D" => derivedSeries ℝ L 1
local notation "Z" => center ℝ L

instance killingD : IsKilling ℝ D := inferInstance

instance killingDC : IsKilling ℂ (ℂ ⊗[ℝ] D) := (isKilling_baseChange_iff ℝ ℂ D).mpr inferInstance

theorem isCompl_ZD : IsCompl (Z : LieIdeal ℝ L).toSubmodule (D).toSubmodule := by
  rw [LieSubmodule.isCompl_toSubmodule]; exact isCompl_center_derivedSeries ℝ L

/-- The derived component. -/
def dPart : L →ₗ[ℝ] D :=
  Submodule.projectionOnto (D).toSubmodule (Z : LieIdeal ℝ L).toSubmodule (isCompl_ZD).symm

/-- The central component. -/
def zPart : L →ₗ[ℝ] Z :=
  Submodule.projectionOnto (Z : LieIdeal ℝ L).toSubmodule (D).toSubmodule isCompl_ZD

theorem zPart_add_dPart (x : L) : ((zPart x : Z) : L) + ((dPart x : D) : L) = x := by
  have h := Submodule.projection_add_projection_eq_self
    (isCompl_ZD (L := L)) x
  exact h

theorem dPart_of_mem {x : L} (hx : x ∈ D) : ((dPart x : D) : L) = x := by
  have := Submodule.projectionOnto_apply_left (isCompl_ZD (L := L)).symm ⟨x, hx⟩
  exact congrArg Subtype.val this

theorem dPart_of_center {x : L} (hx : x ∈ Z) : dPart x = 0 := by
  have := Submodule.projectionOnto_apply_right (isCompl_ZD (L := L)).symm ⟨x, hx⟩
  exact this

theorem zPart_of_mem {x : L} (hx : x ∈ D) : zPart x = 0 :=
  Submodule.projectionOnto_apply_right (isCompl_ZD (L := L)) ⟨x, hx⟩

omit [FiniteDimensional ℝ L] [HasCentralRadical ℝ L] in
theorem lie_mem_D (x y : L) : ⁅x, y⁆ ∈ D := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

theorem lie_eq_lie_dPart (x y : L) : ⁅x, y⁆ = ⁅((dPart x : D) : L), ((dPart y : D) : L)⁆ := by
  have hz' (a : L) (b : L) (ha : a ∈ Z) : ⁅b, a⁆ = 0 := by
    rw [LieModule.mem_maxTrivSubmodule] at ha
    exact ha b
  have hz (a : L) (b : L) (ha : a ∈ Z) : ⁅a, b⁆ = 0 := by
    rw [← lie_skew, hz' a b ha, neg_zero]
  conv_lhs => rw [← zPart_add_dPart x, ← zPart_add_dPart y]
  rw [add_lie, lie_add, lie_add, hz _ _ (zPart x).prop, hz _ _ (zPart x).prop,
    hz' _ _ (zPart y).prop]
  simp

theorem dPart_lie (x y : L) : dPart ⁅x, y⁆ = ⁅dPart x, dPart y⁆ := by
  apply Subtype.ext
  rw [dPart_of_mem (lie_mem_D x y), lie_eq_lie_dPart x y]
  rfl

theorem zPart_lie (x y : L) : zPart ⁅x, y⁆ = 0 := zPart_of_mem (lie_mem_D x y)

theorem lie_center_left {a : L} (ha : a ∈ Z) (b : L) : ⁅a, b⁆ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at ha
  rw [← lie_skew, ha b, neg_zero]

theorem lie_eq_lie_dPart_left (x y : L) : ⁅x, y⁆ = ⁅((dPart x : D) : L), y⁆ := by
  conv_lhs => rw [← zPart_add_dPart x]
  rw [add_lie, lie_center_left (zPart x).prop, zero_add]

/-! ### The derived torus -/

variable (t : LieSubalgebra ℝ L)

/-- The part of `t` in the derived ideal, as a subalgebra of the derived ideal. -/
def dTorus : LieSubalgebra ℝ D := t.comap (derivedSeries ℝ L 1).incl

omit [FiniteDimensional ℝ L] [HasCentralRadical ℝ L] in
theorem mem_dTorus (x : D) : x ∈ dTorus t ↔ (x : L) ∈ t := Iff.rfl

variable {t} (hcent : ∀ x : L, (∀ u ∈ t, ⁅u, x⁆ = 0) → x ∈ t)
include hcent

theorem center_le_torus {z : L} (hz : z ∈ Z) : z ∈ t :=
  hcent z fun u _ => by
    rw [LieModule.mem_maxTrivSubmodule] at hz
    exact hz u

theorem dPart_mem_dTorus {u : L} (hu : u ∈ t) : dPart u ∈ dTorus t := by
  rw [mem_dTorus]
  have h : ((dPart u : D) : L) = u - (zPart u : L) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact zPart_add_dPart u
  rw [h]
  exact t.sub_mem hu (center_le_torus hcent (zPart u).prop)

omit hcent in
omit [FiniteDimensional ℝ L] [HasCentralRadical ℝ L] in
theorem dTorus_abelian [IsLieAbelian t] : IsLieAbelian (dTorus t) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext; apply Subtype.ext
  exact LieSubalgebra.lie_eq_zero_of_mem (H := t) ha hb

theorem dTorus_isCartan [IsLieAbelian t] (B : LinearMap.BilinForm ℝ L)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L) : (dTorus t).IsCartanSubalgebra := by
  have := dTorus_abelian (t := t)
  refine ⟨inferInstance, le_antisymm ?_ (dTorus t).le_normalizer⟩
  intro x hx
  rw [mem_dTorus]
  apply hcent
  intro u hu
  rw [lie_eq_lie_dPart_left]
  have hy := dPart_mem_dTorus hcent hu
  have hxy := ((dTorus t).mem_normalizer_iff x).mp hx _ hy
  rw [mem_dTorus] at hxy hy
  have hcomm : ⁅((dPart u : D) : L), ((⁅x, dPart u⁆ : D) : L)⁆ = 0 :=
    LieSubalgebra.lie_eq_zero_of_mem (H := t) hy hxy
  have he := hi ((dPart u : D) : L) (x : L) ((⁅x, dPart u⁆ : D) : L)
  have hb : ((⁅x, dPart u⁆ : D) : L) = ⁅(x : L), ((dPart u : D) : L)⁆ := rfl
  rw [hb] at hcomm he
  rw [hcomm, map_zero, neg_zero, ← lie_skew, map_neg, LinearMap.neg_apply, neg_eq_zero] at he
  rw [← lie_skew, neg_eq_zero]
  by_contra hn
  exact (hp _ hn).ne' he

end Decomposition

/-! ### Modules -/

section Module
open ToralCartan
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]

local notation "D" => derivedSeries ℝ L 1
local notation "Z" => center ℝ L

/-- Complex-linear extension of `i` times a real linear form on a real Lie subalgebra. -/
def complexify {t : LieSubalgebra ℝ D} (f : Dual ℝ t) : Dual ℂ (complexSub t) where
  toFun z := Complex.I * (f ⟨realPart D z.val, ((mem_complexSub t z.val).mp z.prop).1⟩ : ℂ) -
    (f ⟨imaginaryPart D z.val, ((mem_complexSub t z.val).mp z.prop).2⟩ : ℂ)
  map_add' z w := by
    have h1 : (⟨realPart D (z + w).val, ((mem_complexSub t (z + w).val).mp (z + w).prop).1⟩ : t) =
        ⟨realPart D z.val, ((mem_complexSub t z.val).mp z.prop).1⟩ +
          ⟨realPart D w.val, ((mem_complexSub t w.val).mp w.prop).1⟩ :=
      Subtype.ext (map_add (realPart D) z.val w.val)
    have h2 : (⟨imaginaryPart D (z + w).val,
        ((mem_complexSub t (z + w).val).mp (z + w).prop).2⟩ : t) =
        ⟨imaginaryPart D z.val, ((mem_complexSub t z.val).mp z.prop).2⟩ +
          ⟨imaginaryPart D w.val, ((mem_complexSub t w.val).mp w.prop).2⟩ :=
      Subtype.ext (map_add (imaginaryPart D) z.val w.val)
    rw [h1, h2, map_add, map_add]; push_cast; ring
  map_smul' c z := by
    have h1 : (⟨realPart D (c • z).val, ((mem_complexSub t (c • z).val).mp (c • z).prop).1⟩ : t) =
        c.re • ⟨realPart D z.val, ((mem_complexSub t z.val).mp z.prop).1⟩ -
          c.im • ⟨imaginaryPart D z.val, ((mem_complexSub t z.val).mp z.prop).2⟩ :=
      Subtype.ext (TauCeti.realPart_smul _ c z.val)
    have h2 : (⟨imaginaryPart D (c • z).val,
        ((mem_complexSub t (c • z).val).mp (c • z).prop).2⟩ : t) =
        c.re • ⟨imaginaryPart D z.val, ((mem_complexSub t z.val).mp z.prop).2⟩ +
          c.im • ⟨realPart D z.val, ((mem_complexSub t z.val).mp z.prop).1⟩ :=
      Subtype.ext (TauCeti.imaginaryPart_smul _ c z.val)
    rw [h1, h2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, RingHom.id_apply,
      smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    simp only [smul_eq_mul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem complexify_torusReal {t : LieSubalgebra ℝ D} (f : Dual ℝ t) (x : t) :
    complexify f (torusReal t x) = Complex.I * (f x : ℂ) := by
  have h1 : (⟨realPart D (torusReal t x).val,
      ((mem_complexSub t (torusReal t x).val).mp (torusReal t x).prop).1⟩ : t) = x :=
    Subtype.ext (by
      change TauCeti.realPart D ((1 : ℂ) ⊗ₜ[ℝ] (x : D)) = x
      simp [TauCeti.realPart_tmul])
  have h2 : (⟨imaginaryPart D (torusReal t x).val,
      ((mem_complexSub t (torusReal t x).val).mp (torusReal t x).prop).2⟩ : t) = 0 :=
    Subtype.ext (by
      change TauCeti.imaginaryPart D ((1 : ℂ) ⊗ₜ[ℝ] (x : D)) = 0
      simp [TauCeti.imaginaryPart_tmul])
  change Complex.I * _ - _ = _
  rw [h1, h2, map_zero]; simp

section Rep
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M] [LieModule ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M]

/-- The action of `L` on a module of `ℂ ⊗ [L,L]`, the centre acting by the character `i c`. -/
def rep (c : Dual ℝ Z) : L →ₗ[ℝ] Module.End ℂ M where
  toFun x := toEnd ℂ (ℂ ⊗[ℝ] D) M ((1 : ℂ) ⊗ₜ[ℝ] dPart x) +
    (Complex.I * (c (zPart x) : ℂ)) • (1 : Module.End ℂ M)
  map_add' x y := by
    simp only [map_add, TensorProduct.tmul_add, Complex.ofReal_add, mul_add, add_smul]
    abel
  map_smul' r x := by
    have hA : toEnd ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M ((1 : ℂ) ⊗ₜ[ℝ] dPart (r • x)) =
        r • toEnd ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M ((1 : ℂ) ⊗ₜ[ℝ] dPart x) := by
      have ht : ((1 : ℂ) ⊗ₜ[ℝ] dPart (r • x) : ℂ ⊗[ℝ] derivedSeries ℝ L 1) =
          (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] dPart x) := by
        rw [map_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', ← Complex.coe_smul]
      rw [ht, map_smul, Complex.coe_smul]
    rw [hA, map_smul, map_smul, RingHom.id_apply, smul_add, smul_eq_mul, Complex.ofReal_mul,
      ← Complex.coe_smul r ((Complex.I * _) • _), smul_smul]
    congr 2; ring

theorem rep_apply (c : Dual ℝ Z) (x : L) (m : M) :
    rep c x m = ⁅((1 : ℂ) ⊗ₜ[ℝ] dPart x : ℂ ⊗[ℝ] D), m⁆ + (Complex.I * (c (zPart x) : ℂ)) • m := by
  rfl

theorem rep_lie (c : Dual ℝ Z) (x y : L) :
    rep (M := M) c ⁅x, y⁆ = rep c x * rep c y - rep c y * rep c x := by
  have h1 : ((1 : ℂ) ⊗ₜ[ℝ] dPart ⁅x, y⁆ : ℂ ⊗[ℝ] D) =
      ⁅((1 : ℂ) ⊗ₜ[ℝ] dPart x : ℂ ⊗[ℝ] D), (1 : ℂ) ⊗ₜ[ℝ] dPart y⁆ := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, dPart_lie]
  simp only [rep, LinearMap.coe_mk, AddHom.coe_mk, zPart_lie, map_zero, Complex.ofReal_zero,
    mul_zero, zero_smul, add_zero, h1, LieHom.map_lie, Ring.lie_def]
  generalize toEnd ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M ((1 : ℂ) ⊗ₜ[ℝ] dPart x) = A
  generalize toEnd ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M ((1 : ℂ) ⊗ₜ[ℝ] dPart y) = B
  generalize Complex.I * (c (zPart x) : ℂ) = a
  generalize Complex.I * (c (zPart y) : ℂ) = b
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, mul_comm b a]
  abel

end Rep

/-! ### Real weights on the torus -/

section Weights
variable {t : LieSubalgebra ℝ L} (hcent : ∀ x : L, (∀ u ∈ t, ⁅u, x⁆ = 0) → x ∈ t)

/-- The derived component of a torus element, in the derived torus. -/
def dProj : t →ₗ[ℝ] dTorus t :=
  (dPart ∘ₗ t.toSubmodule.subtype).codRestrict ((dTorus t).toSubmodule) fun u =>
    dPart_mem_dTorus hcent u.prop

/-- The central component of a torus element. -/
def zProj : t →ₗ[ℝ] Z := zPart ∘ₗ t.toSubmodule.subtype

theorem dProj_coe (u : t) : ((dProj hcent u : D) : L) = ((dPart (u : L) : D) : L) := rfl

/-- The real weight on `t` of `i` times a complex linear form on the derived Cartan. -/
def toReal : Dual ℂ (complexSub (dTorus t)) →ₗ[ℝ] Dual ℝ t where
  toFun χ := Complex.imLm ∘ₗ (χ.restrictScalars ℝ) ∘ₗ torusReal (dTorus t) ∘ₗ dProj hcent
  map_add' χ χ' := by ext; simp
  map_smul' r χ := by ext; simp

theorem toReal_apply (χ : Dual ℂ (complexSub (dTorus t))) (u : t) :
    toReal hcent χ u = (χ (torusReal (dTorus t) (dProj hcent u))).im := rfl

theorem toReal_complexify (f : Dual ℝ (dTorus t)) (u : t) :
    toReal hcent (complexify f) u = f (dProj hcent u) := by
  rw [toReal_apply, complexify_torusReal]; simp

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M] [LieModule ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M]

/-- A weight vector of the derived Cartan, with imaginary weight on its real form, is a torus
weight vector of `rep c` with real weight `toReal χ + c ∘ zProj`. -/
theorem rep_torus (c : Dual ℝ Z) (χ : Dual ℂ (complexSub (dTorus t)))
    (hre : ∀ x, (χ (torusReal (dTorus t) x)).re = 0) {m : M}
    (hm : ∀ h : complexSub (dTorus t), ⁅(h : ℂ ⊗[ℝ] derivedSeries ℝ L 1), m⁆ = χ h • m) (u : t) :
    rep c (u : L) m = (Complex.I * ((toReal hcent χ u + c (zProj u) : ℝ) : ℂ)) • m := by
  rw [rep_apply]
  have h1 : ((1 : ℂ) ⊗ₜ[ℝ] dPart (u : L) : ℂ ⊗[ℝ] derivedSeries ℝ L 1) =
      ((torusReal (dTorus t) (dProj hcent u) : complexSub (dTorus t)) : ℂ ⊗[ℝ] _) := rfl
  rw [h1, hm, ← add_smul]
  congr 1
  have h2 : χ (torusReal (dTorus t) (dProj hcent u)) =
      Complex.I * ((toReal hcent χ u : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [toReal_apply, hre]
  rw [h2]; push_cast; ring_nf; rfl

end Weights

/-! ### Highest weight modules -/

section Highest
variable {t : LieSubalgebra ℝ L} (hcent : ∀ x : L, (∀ u ∈ t, ⁅u, x⁆ = 0) → x ∈ t)
  [IsLieAbelian (dTorus t)] [(dTorus t).IsCartanSubalgebra]

local notation "PC" => IsKilling.rootSystem (complexSub (dTorus t))

/-- The inclusion of the derived torus into the torus. -/
def dIncl : dTorus t →ₗ[ℝ] t where
  toFun x := ⟨(x : D), x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of the centre into the torus. -/
def zIncl : Z →ₗ[ℝ] t where
  toFun z := ⟨(z : L), center_le_torus hcent z.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The complex highest weight of the derived Cartan determined by a real weight on `t`. -/
def hwC (f : Dual ℝ t) : Dual ℂ (complexSub (dTorus t)) := complexify (f ∘ₗ dIncl)

theorem toReal_hwC_add (f : Dual ℝ t) (u : t) :
    toReal hcent (hwC f) u + f (zIncl hcent (zProj u)) = f u := by
  rw [hwC, toReal_complexify, LinearMap.comp_apply, ← map_add]
  congr 1
  apply Subtype.ext
  change ((dPart (u : L) : D) : L) + ((zPart (u : L) : Z) : L) = u
  rw [add_comm]; exact zPart_add_dPart _

variable (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
  (hi : B.lieInvariant L)
include hs hp hi

theorem root_re_zero (i : (complexSub (dTorus t)).root) (x : dTorus t) :
    ((PC).root i (torusReal (dTorus t) x)).re = 0 :=
  root_realPart_zero (dTorus t) (B.compl₁₂ (derivedSeries ℝ L 1).incl.toLinearMap
      (derivedSeries ℝ L 1).incl.toLinearMap)
    ⟨fun a b => hs.eq a b⟩ (fun _ ha => hp _ (fun h => ha (Subtype.ext h)))
    (fun a b c => hi a b c) i x

omit hs hp hi in
theorem hwC_re (f : Dual ℝ t) (x : dTorus t) : (hwC f (torusReal (dTorus t) x)).re = 0 := by
  rw [hwC, complexify_torusReal]; simp

theorem re_zero_of_sub_mem (b : (PC).Base) (f : Dual ℝ t) {χ : Dual ℂ (complexSub (dTorus t))}
    (h : hwC f - χ ∈ posRootCone PC b) (x : dTorus t) : (χ (torusReal (dTorus t) x)).re = 0 := by
  have hcone : ∀ ψ ∈ posRootCone PC b, (ψ (torusReal (dTorus t) x)).re = 0 := by
    intro ψ hψ
    obtain ⟨g, rfl⟩ := (mem_posRootCone _ _).mp hψ
    rw [LinearMap.sum_apply, Complex.re_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.smul_apply, nsmul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      root_re_zero B hs hp hi, mul_zero]
  have hχ : χ = hwC f - (hwC f - χ) := by abel
  rw [hχ, LinearMap.sub_apply, Complex.sub_re, hwC_re, hcone _ h, sub_zero]

/-- The real rotation speed of a root on the derived torus. -/
def rootSpeed (i : (complexSub (dTorus t)).root) : Dual ℝ (dTorus t) :=
  Complex.imLm ∘ₗ (((PC).root i).restrictScalars ℝ) ∘ₗ torusReal (dTorus t)

omit hs hp hi in
theorem rootSpeed_apply (i : (complexSub (dTorus t)).root) (x : dTorus t) :
    rootSpeed i x = ((PC).root i (torusReal (dTorus t) x)).im := rfl

theorem root_torusReal (i : (complexSub (dTorus t)).root) (x : dTorus t) :
    (PC).root i (torusReal (dTorus t) x) = Complex.I * (rootSpeed i x : ℂ) := by
  apply Complex.ext
  · rw [root_re_zero B hs hp hi i x]; simp
  · simp [rootSpeed_apply]

theorem rootSpeed_ne_zero (i : (complexSub (dTorus t)).root) : rootSpeed (t := t) i ≠ 0 := by
  intro h
  apply (PC).ne_zero i
  apply form_zero (dTorus t)
  intro x
  rw [root_torusReal B hs hp hi i x, LinearMap.congr_fun h x]
  simp

theorem rootSpeed_injective : Function.Injective (rootSpeed (t := t)) := by
  intro i j hij
  apply (PC).root.injective
  apply sub_eq_zero.mp
  apply form_zero (dTorus t)
  intro h
  rw [LinearMap.sub_apply, root_torusReal B hs hp hi i h, root_torusReal B hs hp hi j h, hij,
    sub_self]

omit hs hp hi in
/-- A real rotation pair in the derived algebra with nonzero speed comes from a root. -/
theorem exists_root_of_pair (a : Dual ℝ (dTorus t)) (ha : a ≠ 0) (p q : D) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hrot : ∀ h : dTorus t, ⁅(h : D), p⁆ = a h • q ∧ ⁅(h : D), q⁆ = -a h • p) :
    ∃ i : (complexSub (dTorus t)).root, rootSpeed i = a := by
  set z : ℂ ⊗[ℝ] D := (1 : ℂ) ⊗ₜ[ℝ] p + Complex.I ⊗ₜ[ℝ] (-q) with hzdef
  have hz0 : z ≠ 0 := by
    intro h
    rw [hzdef, show (0 : ℂ ⊗[ℝ] D) = (1 : ℂ) ⊗ₜ[ℝ] (0 : D) + Complex.I ⊗ₜ[ℝ] (0 : D) by simp,
      one_tmul_add_I_tmul_inj] at h
    rcases hpq with hp0 | hq0
    · exact hp0 h.1
    · exact hq0 (neg_eq_zero.mp h.2)
  have hreal (x : D) (h : dTorus t) (hx : x = h) :
      ⁅((1 : ℂ) ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] D), z⁆ = (Complex.I * (a h : ℂ)) • z := by
    rw [hzdef, lie_add ((1 : ℂ) ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] D) ((1 : ℂ) ⊗ₜ[ℝ] p : ℂ ⊗[ℝ] D)
      (Complex.I ⊗ₜ[ℝ] (-q)), smul_one_tmul_add_I_tmul]
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_neg, hx, (hrot h).1,
      (hrot h).2]
    simp
  have hall (y : complexSub (dTorus t)) : ⁅y, z⁆ = complexify a y • z := by
    obtain ⟨hr, him⟩ := (mem_complexSub _ y.val).mp y.prop
    have hy : (y : ℂ ⊗[ℝ] D) = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart D y.val +
        Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart D y.val) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact (one_tmul_realPart_add_I_tmul_imaginaryPart D y.val).symm
    rw [LieSubalgebra.coe_bracket_of_module, hy, add_lie, smul_lie,
      hreal _ ⟨_, hr⟩ rfl, hreal _ ⟨_, him⟩ rfl, smul_smul, ← add_smul]
    congr 1
    change _ = Complex.I * _ - _
    ring_nf; rw [Complex.I_sq]; ring
  have hmem : z ∈ genWeightSpace (ℂ ⊗[ℝ] D) (complexify a : complexSub (dTorus t) → ℂ) :=
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr hall)
  obtain ⟨w, hw⟩ := exists_weight_coe_eq ℂ (complexSub (dTorus t)) (ℂ ⊗[ℝ] D)
    (fun hb => hz0 (by rw [hb] at hmem; exact hmem))
  have hcx (x : dTorus t) : (w : Dual ℂ (complexSub (dTorus t))) (torusReal (dTorus t) x) =
      Complex.I * (a x : ℂ) := by rw [hw, complexify_torusReal]
  have hnz : w.IsNonZero := by
    intro hzero
    apply ha
    ext x
    have h1 := congrFun hzero (torusReal (dTorus t) x)
    have h2 := hcx x
    change (w : complexSub (dTorus t) → ℂ) (torusReal (dTorus t) x) = _ at h2
    rw [h1] at h2
    simpa using h2
  refine ⟨⟨w, by simpa [LieSubalgebra.root] using hnz⟩, ?_⟩
  ext x
  rw [rootSpeed_apply, LieAlgebra.IsKilling.rootSystem_root_apply]
  change ((w : Dual ℂ (complexSub (dTorus t))) (torusReal (dTorus t) x)).im = _
  rw [hcx]; simp

/-- A root gives a rotation pair in the derived algebra. -/
theorem exists_root_pair (i : (complexSub (dTorus t)).root) :
    ∃ x y : D, x ≠ 0 ∧ ∀ h : dTorus t,
      ⁅(h : D), x⁆ = rootSpeed i h • y ∧ ⁅(h : D), y⁆ = -rootSpeed i h • x := by
  obtain ⟨z, hz, hn⟩ := i.val.exists_ne_zero
  obtain ⟨p, q, rfl⟩ := exists_one_tmul_add_I_tmul z
  have key (h : dTorus t) : ⁅(h : D), p⁆ = -rootSpeed i h • q ∧
      ⁅(h : D), q⁆ = rootSpeed i h • p := by
    have he := IsKilling.lie_eq_smul_of_mem_rootSpace hz (torusReal (dTorus t) h)
    erw [root_torusReal B hs hp hi i h] at he
    replace he : ⁅((1 : ℂ) ⊗ₜ[ℝ] (h : D) : ℂ ⊗[ℝ] D), (1 ⊗ₜ[ℝ] p + Complex.I ⊗ₜ[ℝ] q : ℂ ⊗[ℝ] D)⁆ =
      (Complex.I * (rootSpeed i h : ℂ)) • (1 ⊗ₜ[ℝ] p + Complex.I ⊗ₜ[ℝ] q : ℂ ⊗[ℝ] D) := he
    rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] (h : D) : ℂ ⊗[ℝ] D) ((1 : ℂ) ⊗ₜ[ℝ] p : ℂ ⊗[ℝ] D)
      (Complex.I ⊗ₜ[ℝ] q), smul_one_tmul_add_I_tmul] at he
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_tmul_add_I_tmul_inj] at he
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, zero_smul, zero_sub, Complex.mul_im, one_mul,
      zero_add] at he
    exact ⟨he.1.trans (neg_smul _ _).symm, he.2⟩
  refine ⟨q, p, fun hq => ?_, fun h => ⟨(key h).2, (key h).1⟩⟩
  obtain ⟨h, hh⟩ : ∃ h, rootSpeed i h ≠ 0 := by
    by_contra hc; push Not at hc
    exact rootSpeed_ne_zero B hs hp hi i (LinearMap.ext hc)
  have h2 := (key h).2
  rw [hq, lie_zero] at h2
  have hp0 : p = 0 := (smul_eq_zero.mp h2.symm).resolve_left hh
  exact hn (by rw [hp0, hq]; simp)

/-! ### Bases cut out by a real height -/

instance valuedRealPC : (PC).IsValuedIn ℝ := RootPairing.IsValuedIn.trans PC ℝ ℤ

omit hs hp hi in
theorem height_ne_zero' (η : Dual ℝ (Dual ℂ (complexSub (dTorus t))))
    (hη : ∀ i, η ((PC).root i) ≠ 0) (i : (complexSub (dTorus t)).root) :
    (η : Dual ℂ (complexSub (dTorus t)) →+ ℝ) ((PC).root i) ≠ 0 := hη i

omit hs hp hi in
/-- The base whose positive roots have positive height. -/
def baseOfHeight (η : Dual ℝ (Dual ℂ (complexSub (dTorus t))))
    (hη : ∀ i, η ((PC).root i) ≠ 0) : (PC).Base :=
  letI := (PC).indexNeg
  RootPairing.Base.mk' PC (IsAddIndecomposable.baseOf (PC).root (η : Dual ℂ (complexSub (dTorus t)) →+ ℝ))
    (FundamentalList.linearIndepOn_root_baseOf_real PC η hη)
    (fun i => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf (PC).root
      (η : Dual ℂ (complexSub (dTorus t)) →+ ℝ) i (height_ne_zero' η hη i)
      (((PC).root_reflectionPerm i i).trans ((PC).reflection_apply_self i)))

omit hs hp hi in
theorem mem_baseOfHeight_support (η : Dual ℝ (Dual ℂ (complexSub (dTorus t))))
    (hη : ∀ i, η ((PC).root i) ≠ 0) (i : (complexSub (dTorus t)).root) :
    i ∈ (baseOfHeight η hη).support ↔
      i ∈ IsAddIndecomposable.baseOf (PC).root (η : Dual ℂ (complexSub (dTorus t)) →+ ℝ) := by
  simp [baseOfHeight, RootPairing.Base.mk']

omit hs hp hi in
/-- Positive roots of `baseOfHeight η` are exactly those of positive height. -/
theorem mem_posRoots_baseOfHeight (η : Dual ℝ (Dual ℂ (complexSub (dTorus t))))
    (hη : ∀ i, η ((PC).root i) ≠ 0) (i : (complexSub (dTorus t)).root) :
    i ∈ posRoots PC (baseOfHeight η hη) ↔ 0 < η ((PC).root i) := by
  obtain ⟨f, -, hf, hsum⟩ := (baseOfHeight η hη).exists_root_eq_sum_int i
  have hh := RootPairing.Base.height_eq_sum hsum
  have h1 : η ((PC).root i) =
      ∑ j ∈ (baseOfHeight η hη).support, (f j : ℝ) * η ((PC).root j) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
  have hs : ∀ j ∈ (baseOfHeight η hη).support, 0 < η ((PC).root j) := fun j hj =>
    ((mem_baseOfHeight_support η hη j).mp hj).1
  rw [mem_posRoots]
  rcases hf with hf | hf
  · have hpos : 0 ≤ η ((PC).root i) := by
      rw [h1]; exact Finset.sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast hf.le j)
        (hs j hj).le
    refine ⟨fun _ => lt_of_le_of_ne hpos (hη i).symm, fun _ => ?_⟩
    rw [(baseOfHeight η hη).isPos_iff', hh]
    exact Finset.sum_nonneg fun j _ => hf.le j
  · have hneg : η ((PC).root i) ≤ 0 := by
      rw [h1]; exact Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast hf.le j) (hs j hj).le
    refine ⟨fun hp => ?_, fun hp => absurd hp (not_lt.mpr hneg)⟩
    have h2 : (baseOfHeight η hη).height i ≤ 0 := by
      rw [hh]; exact Finset.sum_nonpos fun j _ => hf.le j
    exact absurd (((baseOfHeight η hη).isPos_iff).mp hp) (not_lt.mpr h2)

end Highest

section Module'
variable {t : LieSubalgebra ℝ L} (hcent : ∀ x : L, (∀ u ∈ t, ⁅u, x⁆ = 0) → x ∈ t)
  [IsLieAbelian (dTorus t)] [(dTorus t).IsCartanSubalgebra]
  (b : (IsKilling.rootSystem (complexSub (dTorus t))).Base) (f : Dual ℝ t)

/-- The highest weight module `L(λ)` of `ℂ ⊗ [L,L]`. -/
abbrev HWMod := irreducibleQuotient b (hwC f)

/-- The action of `L` on `L(λ)`, the centre acting by `i λ`. -/
def hwRep : L →ₗ[ℝ] Module.End ℂ (HWMod b f) := rep (f ∘ₗ zIncl hcent)

theorem hwRep_lie (x y : L) : hwRep hcent b f ⁅x, y⁆ =
    hwRep hcent b f x * hwRep hcent b f y - hwRep hcent b f y * hwRep hcent b f x :=
  rep_lie _ x y

theorem finiteDimensional_HWMod (hd : IsDominantIntegral b (hwC f)) :
    FiniteDimensional ℂ (HWMod b f) :=
  finiteDimensional_irreducibleQuotient_of_isDominantIntegral hd

variable [FiniteDimensional ℂ (HWMod b f)]

/-- Indices of a weight basis. -/
abbrev WIdx := Σ χ : Weight ℂ (complexSub (dTorus t)) (HWMod b f),
  Fin (finrank ℂ (weightSpace (HWMod b f) (χ : complexSub (dTorus t) → ℂ)))

/-- A basis of weight vectors. -/
def wBasis : Basis (WIdx b f) ℂ (HWMod b f) := by
  classical
  exact (isInternal_weightSpace ℂ (complexSub (dTorus t)) (HWMod b f)).collectedBasis
    fun χ => Module.finBasis ℂ _

/-- The complex weight of a basis vector. -/
def wtC (i : WIdx b f) : Dual ℂ (complexSub (dTorus t)) := (i.1 : Dual ℂ (complexSub (dTorus t)))

theorem wBasis_mem (i : WIdx b f) :
    wBasis b f i ∈ weightSpace (HWMod b f) (i.1 : complexSub (dTorus t) → ℂ) := by
  classical
  unfold wBasis
  exact (isInternal_weightSpace ℂ (complexSub (dTorus t)) (HWMod b f)).collectedBasis_mem _ i

theorem lie_wBasis (i : WIdx b f) (h : complexSub (dTorus t)) :
    ⁅(h : ℂ ⊗[ℝ] derivedSeries ℝ L 1), wBasis b f i⁆ = wtC b f i h • wBasis b f i := by
  have := (mem_weightSpace _ _).mp (wBasis_mem b f i) h
  simpa [wtC] using this

theorem hwC_sub_wtC_mem (i : WIdx b f) :
    hwC f - wtC b f i ∈ posRootCone (IsKilling.rootSystem (complexSub (dTorus t))) b := by
  apply sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_irreducibleQuotientGenerator b (hwC f))
    (lieSpan_irreducibleQuotientGenerator_eq_top b (hwC f))
  simpa [wtC] using i.1.genWeightSpace_ne_bot

/-- The real torus weight of a basis vector. -/
def wt (i : WIdx b f) : Dual ℝ t := toReal hcent (wtC b f i) + f ∘ₗ zIncl hcent ∘ₗ zProj

theorem hwRep_wBasis (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hi : B.lieInvariant L) (i : WIdx b f) (u : t) :
    hwRep hcent b f (u : L) (wBasis b f i) = (Complex.I * (wt hcent b f i u : ℂ)) • wBasis b f i :=
  rep_torus hcent _ _ (re_zero_of_sub_mem B hs hp hi b f (hwC_sub_wtC_mem b f i))
    (lie_wBasis b f i) u

/-- The weights are `λ` minus nonnegative integer combinations of the simple real roots. -/
theorem wt_eq (i : WIdx b f) : ∃ n : (complexSub (dTorus t)).root → ℕ,
    wt hcent b f i = f - ∑ j ∈ b.support,
      n j • toReal hcent ((IsKilling.rootSystem (complexSub (dTorus t))).root j) := by
  obtain ⟨n, hn⟩ := (mem_posRootCone _ _).mp (hwC_sub_wtC_mem b f i)
  refine ⟨n, ?_⟩
  have h1 : toReal hcent (hwC f - wtC b f i) = ∑ j ∈ b.support,
      n j • toReal hcent ((IsKilling.rootSystem (complexSub (dTorus t))).root j) := by
    rw [hn, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_nsmul _ _ _
  rw [← h1, map_sub]
  ext u
  have h2 := toReal_hwC_add hcent f u
  simp only [wt, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  linarith

/-- The weight basis computes the formal character. -/
theorem sum_single_wtC :
    ∑ i : WIdx b f, AddMonoidAlgebra.single (wtC b f i) (1 : ℤ) =
      formalCharacter ℂ (complexSub (dTorus t)) (HWMod b f) := by
  rw [formalCharacter_eq_sum_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wtC]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, AddMonoidAlgebra.smul_single,
    genWeightSpace_eq_weightSpace, nsmul_eq_mul, mul_one]

/-- Transport of formal characters to real torus weights. -/
def charMap : AddMonoidAlgebra ℤ (Dual ℂ (complexSub (dTorus t))) →+*
    AddMonoidAlgebra ℂ (Dual ℝ t) :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (toReal hcent).toAddMonoidHom).comp
    (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ))

theorem charMap_single (χ : Dual ℂ (complexSub (dTorus t))) (n : ℤ) :
    charMap hcent (AddMonoidAlgebra.single χ n) = AddMonoidAlgebra.single (toReal hcent χ) (n : ℂ) := by
  simp [charMap]

theorem fch_eq : ∑ i : WIdx b f, AddMonoidAlgebra.single (wt hcent b f i) (1 : ℂ) =
    AddMonoidAlgebra.single (f ∘ₗ zIncl hcent ∘ₗ zProj) (1 : ℂ) *
      charMap hcent (formalCharacter ℂ (complexSub (dTorus t)) (HWMod b f)) := by
  rw [← sum_single_wtC, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charMap_single, AddMonoidAlgebra.single_mul_single, Int.cast_one, mul_one, wt, add_comm]

/-- **Weyl character formula** for `hwRep`, transported to the real torus weights. -/
theorem weyl_character [Fintype (IsKilling.rootSystem (complexSub (dTorus t))).weylGroup] :
    (∑ i : WIdx b f, AddMonoidAlgebra.single (wt hcent b f i) (1 : ℂ)) *
        charMap hcent (TauCeti.weylDenominator (IsKilling.rootSystem (complexSub (dTorus t))) b) =
      AddMonoidAlgebra.single (f ∘ₗ zIncl hcent ∘ₗ zProj) (1 : ℂ) *
        charMap hcent (TauCeti.weylNumerator (IsKilling.rootSystem (complexSub (dTorus t))) b (hwC f)) := by
  rw [fch_eq, mul_assoc, ← map_mul,
    formalCharacter_mul_weylDenominator_eq_weylNumerator
      (isHighestWeightVector_irreducibleQuotientGenerator b (hwC f))
      (lieSpan_irreducibleQuotientGenerator_eq_top b (hwC f))]

end Module'

end Module

section Formal
variable {M : Type} [AddCommGroup M] [Module ℝ M]

theorem single_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → M) :
    AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : ℂ) = ∏ i ∈ s, AddMonoidAlgebra.single (f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, AddMonoidAlgebra.single_mul_single,
      mul_one]

theorem half_factor (r : M) :
    AddMonoidAlgebra.single ((1 / 2 : ℝ) • r) (1 : ℂ) * (1 - AddMonoidAlgebra.single (-r) 1) =
      AddMonoidAlgebra.single ((1 / 2 : ℝ) • r) 1 - AddMonoidAlgebra.single (-((1 / 2 : ℝ) • r)) 1 := by
  rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 2
  module

end Formal

/-! ### The Lie algebra of the spin isotropy cover -/

section Cover
open Manifold TauCeti.Lie ToralCartan
open scoped Manifold ContDiff
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} (P : Presentation X)

/-- The Lie algebra `𝔨̂` of the spin isotropy cover, on its tangent space at `1`. -/
abbrev KL := GroupLieAlgebra (model (spinCover P).H.E) (spinCover P).H.G

instance : FiniteDimensional ℝ (KL P) := inferInstanceAs (FiniteDimensional ℝ (spinCover P).H.E)

theorem kl_bracket (a b : KL P) : ⁅a, b⁆ = groupBracket (spinCover P).H a b := rfl

theorem exists_coverB : ∃ B : LinearMap.BilinForm ℝ (KL P), B.IsSymm ∧
    (∀ x, x ≠ 0 → 0 < B x x) ∧ B.lieInvariant (KL P) := by
  obtain ⟨B, hs, hp, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant
    (I := model (spinCover P).H.E) (G := (spinCover P).H.G)
  have hi := lieInvariant_of_isInvariantForm hAd
  let e := (lieCoords (spinCover P).H).symm
  refine ⟨B.compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap,
    ⟨fun x y => hs.eq _ _⟩, fun x hx => hp _ (fun h => hx (e.injective (h.trans e.map_zero.symm))),
    fun x y z => ?_⟩
  change B (e ⁅x, y⁆) (e z) = -B (e y) (e ⁅x, z⁆)
  rw [LieEquiv.map_lie, LieEquiv.map_lie]
  exact hi _ _ _

/-- An invariant inner product on `𝔨̂`. -/
def coverB : LinearMap.BilinForm ℝ (KL P) := (exists_coverB P).choose
theorem coverB_symm : (coverB P).IsSymm := (exists_coverB P).choose_spec.1
theorem coverB_pos : ∀ x, x ≠ 0 → 0 < coverB P x x := (exists_coverB P).choose_spec.2.1
theorem coverB_inv : (coverB P).lieInvariant (KL P) := (exists_coverB P).choose_spec.2.2

instance : HasCentralRadical ℝ (KL P) :=
  hasCentralRadical_of_posDef (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P)

/-- The covering differential as a Lie algebra map. -/
def cD : KL P →ₗ⁅ℝ⁆ GroupLieAlgebra (model P.group.E) P.group.G where
  toLinearMap := (coverD P).toLinearMap
  map_lie' {a b} := coverD_bracket P a b

theorem cD_apply (x : KL P) : cD P x = coverD P x := rfl

theorem cD_injective : Function.Injective (cD P) := coverD_injective P

/-- A linear left inverse of `cD`. -/
def cI : P.group.E →ₗ[ℝ] KL P := (coverInverse P).toLinearMap

theorem cD_cI {v : P.group.E} (hv : v ∈ torusLie P) : cD P (cI P v) = v :=
  coverD_coverInverse P v hv

theorem cI_cD (x : KL P) : cI P (cD P x) = x := coverInverse_coverD P x

/-- The Lie algebra of the maximal torus of the cover: the preimage of `Lie(T_K)`. -/
def torusK : LieSubalgebra ℝ (KL P) where
  carrier := {x | coverD P x ∈ torusLie P}
  add_mem' {a b} ha hb := by
    change cD P (a + b) ∈ torusLie P
    rw [map_add]; exact (torusLie P).add_mem ha hb
  zero_mem' := by change cD P 0 ∈ torusLie P; rw [map_zero]; exact (torusLie P).zero_mem
  smul_mem' c {a} ha := by
    change cD P (c • a) ∈ torusLie P
    rw [map_smul]; exact (torusLie P).smul_mem c ha
  lie_mem' {a b} ha hb := by
    change cD P ⁅a, b⁆ ∈ torusLie P
    rw [LieHom.map_lie]
    change groupBracket P.group (coverD P a) (coverD P b) ∈ torusLie P
    rw [torusLie_abelian P _ _ ha hb]; exact (torusLie P).zero_mem

theorem mem_torusK (x : KL P) : x ∈ torusK P ↔ coverD P x ∈ torusLie P := Iff.rfl

instance : IsLieAbelian (torusK P) := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  apply cD_injective P
  change cD P ⁅a, b⁆ = cD P 0
  rw [LieHom.map_lie, map_zero]
  exact torusLie_abelian P _ _ ha hb

theorem torusK_central : ∀ x : KL P, (∀ u ∈ torusK P, ⁅u, x⁆ = 0) → x ∈ torusK P := by
  intro x hx
  apply torusLie_central P _ (coverD_mem P x)
  intro v hv
  have hv' : cI P v ∈ torusK P := by
    rw [mem_torusK, ← cD_apply, cD_cI P hv]; exact hv
  have h := congrArg (cD P) (hx _ hv')
  rw [LieHom.map_lie, map_zero, cD_cI P hv] at h
  exact h

instance : IsLieAbelian (dTorus (torusK P)) := dTorus_abelian

instance : (dTorus (torusK P)).IsCartanSubalgebra :=
  dTorus_isCartan (torusK_central P) (coverB P) (coverB_pos P) (coverB_inv P)

/-- `Lie(T̂_K) ≅ Lie(T_K)` through the covering differential. -/
def torusEquiv : torusK P ≃ₗ[ℝ] torusLie P where
  toFun x := ⟨cD P x.val, x.prop⟩
  map_add' x y := Subtype.ext (map_add (cD P) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (cD P) c x.val)
  invFun v := ⟨cI P v, by rw [mem_torusK, ← cD_apply, cD_cI P v.prop]; exact v.prop⟩
  left_inv x := Subtype.ext (cI_cD P x.val)
  right_inv v := Subtype.ext (cD_cI P v.prop)

theorem torusEquiv_coe (x : torusK P) : (torusEquiv P x : P.group.E) = cD P x.val := rfl

/-! ### Highest weight modules of `𝔨̂` -/

/-- Transport of weights from `Lie(T̂_K)` to `Lie(T_K)`. -/
def dualT : Dual ℝ (torusK P) ≃ₗ[ℝ] Dual ℝ (torusLie P) := (torusEquiv P).symm.dualMap

theorem dualT_apply (ν : Dual ℝ (torusK P)) (w : KL P) (hw : coverD P w ∈ torusLie P) :
    dualT P ν ⟨coverD P w, hw⟩ = ν ⟨w, hw⟩ := by
  change ν ((torusEquiv P).symm ⟨coverD P w, hw⟩) = _
  congr 1
  exact Subtype.ext (cI_cD P w)

/-- The real root of `K` on `Lie(T_K)` attached to a root of the derived Cartan. -/
def realRootK (j : (complexSub (dTorus (torusK P))).root) : Dual ℝ (torusLie P) :=
  dualT P (toReal (torusK_central P) ((IsKilling.rootSystem (complexSub (dTorus (torusK P)))).root j))

/-- Transport of formal characters of the derived Cartan to `Lie(T_K)`. -/
def charMapK : AddMonoidAlgebra ℤ (Dual ℂ (complexSub (dTorus (torusK P)))) →+*
    AddMonoidAlgebra ℂ (Dual ℝ (torusLie P)) :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (dualT P).toLinearMap.toAddMonoidHom).comp
    (charMap (torusK_central P))

theorem realRootK_apply (j : (complexSub (dTorus (torusK P))).root) (u : torusLie P) :
    realRootK P j u = rootSpeed j (dProj (torusK_central P) ((torusEquiv P).symm u)) := rfl

theorem dProj_dIncl {t : LieSubalgebra ℝ (KL P)} (hc : ∀ x : KL P, (∀ u ∈ t, ⁅u, x⁆ = 0) → x ∈ t)
    (h : dTorus t) : dProj hc (dIncl h) = h :=
  Subtype.ext (Subtype.ext (dPart_of_mem (h : derivedSeries ℝ (KL P) 1).prop))

/-- Every root of the derived Cartan gives a root of `K`. -/
theorem realRootK_mem (j : (complexSub (dTorus (torusK P))).root) :
    realRootK P j ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) := by
  have hc := torusK_central P
  obtain ⟨x, y, hx, hxy⟩ := exists_root_pair (coverB P) (coverB_symm P) (coverB_pos P)
    (coverB_inv P) j
  refine ⟨fun h0 => ?_, cD P x, coverD_mem P _, cD P y, coverD_mem P _,
    fun h => hx (Subtype.ext (cD_injective P (h.trans (map_zero _).symm))), fun u => ?_⟩
  · obtain ⟨h, hh⟩ : ∃ h, rootSpeed j h ≠ 0 := by
      by_contra hn; push Not at hn
      exact rootSpeed_ne_zero (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P) j
        (LinearMap.ext hn)
    apply hh
    have := LinearMap.congr_fun h0 (torusEquiv P (dIncl h))
    rw [realRootK_apply, LinearEquiv.symm_apply_apply, dProj_dIncl] at this
    exact this
  · have hu : ((torusEquiv P).symm u : KL P) = cI P u := rfl
    have hb (z : derivedSeries ℝ (KL P) 1) : groupBracket P.group (u : P.group.E) (cD P z) =
        cD P ⁅((dProj hc ((torusEquiv P).symm u) : derivedSeries ℝ (KL P) 1) : KL P), (z : KL P)⁆ := by
      rw [dProj_coe, ← lie_eq_lie_dPart_left, hu, LieHom.map_lie, cD_cI P u.prop]
      rfl
    have e (z : derivedSeries ℝ (KL P) 1) :
        ⁅((dProj hc ((torusEquiv P).symm u) : derivedSeries ℝ (KL P) 1) : KL P), (z : KL P)⁆ =
        ((⁅(dProj hc ((torusEquiv P).symm u) : derivedSeries ℝ (KL P) 1), z⁆ :
          derivedSeries ℝ (KL P) 1) : KL P) := rfl
    refine ⟨?_, ?_⟩
    · rw [hb, e, (hxy _).1, realRootK_apply]
      exact map_smul (cD P) _ _
    · rw [hb, e, (hxy _).2, realRootK_apply]
      exact map_smul (cD P) _ _

/-! ### The base adapted to the chamber point -/

local notation "PK" => IsKilling.rootSystem (complexSub (dTorus (torusK P)))

/-- The rotation speed at the chamber point, as a real functional on complex linear forms. -/
def heightK : Dual ℝ (Dual ℂ (complexSub (dTorus (torusK P)))) where
  toFun χ := toReal (torusK_central P) χ ((torusEquiv P).symm (chamberPoint P))
  map_add' χ χ' := by rw [map_add]; rfl
  map_smul' c χ := by rw [map_smul]; rfl

theorem heightK_root (j : (complexSub (dTorus (torusK P))).root) :
    heightK P ((PK).root j) = realRootK P j (chamberPoint P) := rfl

theorem realRootK_chamber_ne_zero (j : (complexSub (dTorus (torusK P))).root) :
    realRootK P j (chamberPoint P) ≠ 0 := by
  obtain ⟨h0, x, -, y, -, hx, hp⟩ := realRootK_mem P j
  exact chamberRegular P _ ⟨h0, x, trivial, y, trivial, hx, hp⟩

theorem heightK_ne_zero (j : (complexSub (dTorus (torusK P))).root) :
    heightK P ((PK).root j) ≠ 0 := by
  rw [heightK_root]; exact realRootK_chamber_ne_zero P j

/-- The base of the derived root system adapted to the chamber point of `K`. -/
def adaptedBaseK : (PK).Base := baseOfHeight (heightK P) (heightK_ne_zero P)

theorem posRoots_adaptedBaseK (i : (complexSub (dTorus (torusK P))).root) :
    i ∈ posRoots PK (adaptedBaseK P) ↔ 0 < realRootK P i (chamberPoint P) := by
  rw [adaptedBaseK, mem_posRoots_baseOfHeight, heightK_root]

theorem realRootK_mem_positiveRootsK {i : (complexSub (dTorus (torusK P))).root}
    (hi : i ∈ posRoots PK (adaptedBaseK P)) : realRootK P i ∈ positiveRootsK P :=
  ⟨realRootK_mem P i, (posRoots_adaptedBaseK P i).mp hi⟩

theorem realRootK_injective : Function.Injective (realRootK P) := by
  intro i j hij
  apply rootSpeed_injective (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P)
  ext h
  have e := LinearMap.congr_fun hij (torusEquiv P (dIncl h))
  rw [realRootK_apply, realRootK_apply, LinearEquiv.symm_apply_apply, dProj_dIncl] at e
  exact e

theorem cD_cI_of_mem {v : P.group.E} (hv : v ∈ sigmaEigenspace P 1) : cD P (cI P v) = v := by
  rw [← range_coverD] at hv
  obtain ⟨w, rfl⟩ := hv
  exact congrArg (cD P) (cI_cD P w)

theorem dIncl_add_zIncl (u : torusK P) :
    dIncl (dProj (torusK_central P) u) + zIncl (torusK_central P) (zProj u) = u := by
  apply Subtype.ext
  change ((dPart (u : KL P) : derivedSeries ℝ (KL P) 1) : KL P) + ((zPart (u : KL P) :
    center ℝ (KL P)) : KL P) = u
  rw [add_comm]; exact zPart_add_dPart _

set_option maxHeartbeats 1000000 in
/-- Every root of `K` is the real root of a root of the derived Cartan. -/
theorem exists_realRootK_eq (α : Dual ℝ (torusLie P))
    (hα : α ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1)) :
    ∃ j, realRootK P j = α := by
  have hc := torusK_central P
  obtain ⟨hα0, x, hxK, y, hyK, hx0, hrot⟩ := hα
  have hu (u : torusLie P) (w : KL P) (hw : cD P w = (u : P.group.E)) (z : KL P) :
      cD P ⁅w, z⁆ = groupBracket P.group (u : P.group.E) (cD P z) := by
    rw [LieHom.map_lie, hw]; rfl
  have hX := cD_cI_of_mem P hxK
  have hY := cD_cI_of_mem P hyK
  -- `y ≠ 0`
  obtain ⟨u₁, hu₁⟩ : ∃ u, α u ≠ 0 := by
    by_contra hn; push Not at hn; exact hα0 (LinearMap.ext hn)
  have hy0 : y ≠ 0 := by
    intro hy
    have := (hrot u₁).2
    rw [hy, FundamentalList.groupBracket_zero P.group, eq_comm, smul_eq_zero] at this
    exact this.elim (fun h => hu₁ (neg_eq_zero.mp h)) hx0
  -- `α` kills central directions
  have hcen (z : center ℝ (KL P)) : α (torusEquiv P (zIncl hc z)) = 0 := by
    have h1 := (hrot (torusEquiv P (zIncl hc z))).1
    rw [← hX, ← hu _ (z : KL P) rfl, lie_center_left z.prop, map_zero] at h1
    have h2 : α (torusEquiv P (zIncl hc z)) • y = 0 := h1.symm
    exact (smul_eq_zero.mp h2).resolve_right hy0
  -- the rotation pair in the derived algebra
  let a : Dual ℝ (dTorus (torusK P)) := α ∘ₗ (torusEquiv P).toLinearMap ∘ₗ dIncl
  have key (h : dTorus (torusK P)) (w w' : KL P) (c : ℝ)
      (hw : ⁅(((h : derivedSeries ℝ (KL P) 1)) : KL P), w⁆ = c • w') :
      ⁅(h : derivedSeries ℝ (KL P) 1), dPart w⁆ = c • dPart w' := by
    apply Subtype.ext
    change ⁅((h : derivedSeries ℝ (KL P) 1) : KL P), ((dPart w : derivedSeries ℝ (KL P) 1) : KL P)⁆ =
      ((c • dPart w' : derivedSeries ℝ (KL P) 1) : KL P)
    have e1 : ⁅((h : derivedSeries ℝ (KL P) 1) : KL P),
        ((dPart w : derivedSeries ℝ (KL P) 1) : KL P)⁆ =
        ⁅((h : derivedSeries ℝ (KL P) 1) : KL P), w⁆ := by
      rw [lie_eq_lie_dPart ((h : derivedSeries ℝ (KL P) 1) : KL P) w,
        dPart_of_mem (h : derivedSeries ℝ (KL P) 1).prop]
    rw [e1, ← dPart_of_mem (lie_mem_D ((h : derivedSeries ℝ (KL P) 1) : KL P) w), hw, map_smul]
  have hlift (h : dTorus (torusK P)) (v v' : P.group.E) (hv : v ∈ sigmaEigenspace P 1)
      (hv' : v' ∈ sigmaEigenspace P 1) (c : ℝ)
      (he : groupBracket P.group (torusEquiv P (dIncl h) : P.group.E) v = c • v') :
      ⁅(((h : derivedSeries ℝ (KL P) 1)) : KL P), cI P v⁆ = c • cI P v' := by
    apply cD_injective P
    rw [hu (torusEquiv P (dIncl h)) ((h : derivedSeries ℝ (KL P) 1) : KL P) rfl,
      cD_cI_of_mem P hv, he, map_smul, cD_cI_of_mem P hv']
    rfl
  have hpair (h : dTorus (torusK P)) :
      ⁅(h : derivedSeries ℝ (KL P) 1), dPart (cI P x)⁆ = a h • dPart (cI P y) ∧
      ⁅(h : derivedSeries ℝ (KL P) 1), dPart (cI P y)⁆ = -a h • dPart (cI P x) :=
    ⟨key h _ _ _ (hlift h x y hxK hyK _ (hrot _).1),
      key h _ _ _ (hlift h y x hyK hxK _ (hrot _).2)⟩
  have ha : a ≠ 0 := by
    intro ha0
    apply hα0
    ext u
    rw [← LinearEquiv.apply_symm_apply (torusEquiv P) u, ← dIncl_add_zIncl P ((torusEquiv P).symm u),
      map_add, map_add, hcen, add_zero]
    exact LinearMap.congr_fun ha0 _
  have hpq : dPart (cI P x) ≠ 0 ∨ dPart (cI P y) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hcx : cI P x ∈ center ℝ (KL P) := by
      have := zPart_add_dPart (cI P x)
      rw [hn.1, ZeroMemClass.coe_zero, add_zero] at this
      rw [← this]; exact (zPart (cI P x)).prop
    have h1 := (hrot u₁).1
    obtain ⟨w, hw⟩ : ∃ w : KL P, cD P w = (u₁ : P.group.E) := ⟨cI P u₁, cD_cI P u₁.prop⟩
    rw [← hX, ← hu u₁ w hw, ← lie_skew, lie_center_left hcx, neg_zero, map_zero] at h1
    have h2 : α u₁ • y = 0 := h1.symm
    exact (smul_eq_zero.mp h2).elim hu₁ hy0
  obtain ⟨j, hj⟩ := exists_root_of_pair a ha _ _ hpq hpair
  refine ⟨j, ?_⟩
  ext u
  rw [realRootK_apply, hj]
  conv_rhs => rw [← LinearEquiv.apply_symm_apply (torusEquiv P) u,
    ← dIncl_add_zIncl P ((torusEquiv P).symm u), map_add, map_add, hcen, add_zero]
  rfl

/-! ### The Weyl denominator of `K` -/

set_option maxHeartbeats 2000000 in
theorem positiveRootsK_eq_image [DecidableEq (Dual ℝ (torusLie P))] :
    (positiveRootsK_finite P).toFinset =
      (posRootsFinset PK (adaptedBaseK P)).image (realRootK P) := by
  ext α
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, mem_posRootsFinset]
  constructor
  · rintro ⟨hα, hpos⟩
    obtain ⟨j, rfl⟩ := exists_realRootK_eq P α hα
    exact ⟨j, (posRoots_adaptedBaseK P j).mpr hpos, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact realRootK_mem_positiveRootsK P hj

/-- The half sum of the positive roots of `K`. -/
def rhoK : Dual ℝ (torusLie P) :=
  ∑ i ∈ posRootsFinset PK (adaptedBaseK P), (1 / 2 : ℝ) • realRootK P i

theorem charMapK_single (χ : Dual ℂ (complexSub (dTorus (torusK P)))) (n : ℤ) :
    charMapK P (AddMonoidAlgebra.single χ n) =
      AddMonoidAlgebra.single (dualT P (toReal (torusK_central P) χ)) (n : ℂ) := by
  simp [charMapK, charMap_single]

set_option maxHeartbeats 1000000 in
theorem charMapK_neg_root (i : (complexSub (dTorus (torusK P))).root) :
    charMapK P (AddMonoidAlgebra.single (-(PK).root i) 1) =
      AddMonoidAlgebra.single (-realRootK P i) (1 : ℂ) := by
  have h : dualT P (toReal (torusK_central P) (-(PK).root i)) = -realRootK P i := by
    rw [map_neg, map_neg]; rfl
  rw [charMapK_single, h]
  simp

set_option maxHeartbeats 4000000 in
/-- `∏_{α>0} (e^{α/2} - e^{-α/2}) = e^{ρ_K} ∏_{α>0} (1 - e^{-α})`. -/
theorem weylElt_eq : weylElt P = AddMonoidAlgebra.single (rhoK P) (1 : ℂ) *
    charMapK P (TauCeti.weylDenominator PK (adaptedBaseK P)) := by
  classical
  rw [weylElt, positiveRootsK_eq_image,
    Finset.prod_image (realRootK_injective P).injOn, TauCeti.weylDenominator_def,
    map_prod, rhoK, single_sum_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_one, charMapK_neg_root]
  exact (half_factor (realRootK P i)).symm

/-- Conversion of the character formula of `exists_coverModule` (for the adapted base) to the
symmetric normalisation `weylElt P = ∏_{α ∈ Φ⁺_K} (e^{α/2} - e^{-α/2})`. -/
theorem weylElt_mul_fch {ι : Type} [Fintype ι] (ν : ι → Dual ℝ (torusLie P))
    (c : Dual ℝ (torusLie P)) (N : AddMonoidAlgebra ℂ (Dual ℝ (torusLie P)))
    (h : (∑ i, AddMonoidAlgebra.single (ν i) (1 : ℂ)) *
      charMapK P (TauCeti.weylDenominator PK (adaptedBaseK P)) =
        AddMonoidAlgebra.single c (1 : ℂ) * N) :
    weylElt P * ∑ i, AddMonoidAlgebra.single (ν i) (1 : ℂ) =
      AddMonoidAlgebra.single (rhoK P + c) (1 : ℂ) * N := by
  rw [weylElt_eq, mul_assoc, mul_comm (charMapK P _), h, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, mul_one]

set_option maxHeartbeats 1000000 in
/-- **Highest weight modules of `𝔨̂`.** For a base `b` of the roots of the derived Cartan and a real
weight `f` on `Lie(T̂_K)` whose complexification is dominant integral, there is a finite-dimensional
complex representation of `𝔨̂` with a basis of torus weight vectors, whose weights are `λ = f ∘ cD⁻¹`
minus nonnegative integer combinations of simple real roots, satisfying the Weyl character formula
(in TauCeti's normalisation `Δ = ∏_{α>0} (1 - e^{-α})`, `N = ∑_w sgn(w) e^{w ⬝ λ}`, with the centre
acting through `c = λ|_𝔷`). -/
theorem exists_coverModule (b : (IsKilling.rootSystem (complexSub (dTorus (torusK P)))).Base)
    (f : Dual ℝ (torusK P)) (hd : IsDominantIntegral b (hwC f)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V) (ι : Type) (_ : Fintype ι) (v : Basis ι ℂ V)
      (ν : ι → Dual ℝ (torusLie P)) (c : Dual ℝ (torusLie P)),
      (∀ a a', d (groupBracket (spinCover P).H a a') = d a * d a' - d a' * d a) ∧
      (∀ i (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
        d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i) ∧
      (∀ i, ∃ n : (complexSub (dTorus (torusK P))).root → ℕ,
        ν i = dualT P f - ∑ j ∈ b.support, n j • realRootK P j) ∧
      ∀ [Fintype (IsKilling.rootSystem (complexSub (dTorus (torusK P)))).weylGroup],
        (∑ i, AddMonoidAlgebra.single (ν i) (1 : ℂ)) *
            charMapK P (TauCeti.weylDenominator
              (IsKilling.rootSystem (complexSub (dTorus (torusK P)))) b) =
          AddMonoidAlgebra.single c (1 : ℂ) *
            charMapK P (TauCeti.weylNumerator
              (IsKilling.rootSystem (complexSub (dTorus (torusK P)))) b (hwC f)) := by
  have hc := torusK_central P
  have := finiteDimensional_HWMod b f hd
  refine ⟨HWMod b f, inferInstance, inferInstance, inferInstance, hwRep hc b f, WIdx b f,
    inferInstance, wBasis b f, fun i => dualT P (wt hc b f i),
    dualT P (f ∘ₗ zIncl hc ∘ₗ zProj), fun a a' => hwRep_lie hc b f a a', ?_, ?_, ?_⟩
  · intro i w hw
    beta_reduce
    rw [dualT_apply P _ w hw]
    exact hwRep_wBasis hc b f (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P) i ⟨w, hw⟩
  · intro i
    have h := wt_eq hc b f i
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    beta_reduce
    rw [hn, map_sub, map_sum]
    congr 1
  · intro _
    have h := congrArg (AddMonoidAlgebra.mapDomainRingHom ℂ (dualT P).toLinearMap.toAddMonoidHom)
      (weyl_character hc b f)
    simp only [map_mul, map_sum, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single] at h
    exact h

end Cover

end ReductiveModules
end CartanDetection

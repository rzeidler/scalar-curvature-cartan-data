module
public import CartanDetection.Lib.CoverIntegration
public import TauCeti.Geometry.Lie.Exponential.BCH.Basic
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-! Characters of compact Lie groups with prescribed differential, and the countability
hypothesis of the integration theorem for irreducible representations of the spin cover.

A real-linear functional `μ : 𝔲 → ℂ` which is `Ad`-invariant and satisfies the period condition
`exp w = 1 → e^{μ w} = 1` is the differential of a continuous character. The function
`exp w ↦ e^{μ w}` is well defined on the identity component by torus conjugacy. It is a class
function, and multiplicative on pairs `(g, exp v)` with `Ad g v = v` (conjugate the closed
one-parameter subgroup of `v` into a maximal torus through `g` inside the centraliser of `g`).
Near `g`, every element has the form `exp(-z) g exp(v) exp(z)` with `Ad g v = v`, by the inverse
function theorem applied to the local Baker–Campbell–Hausdorff law; this gives the derivative
along left-invariant directions, and an ODE argument gives multiplicativity.

For an irreducible skew-Hermitian representation `d` of the spin cover, the character of
`μ = tr ∘ d` matches the determinant of the operator exponentials, and Schur's lemma makes the
determinant-one commutant finite, so `countable_of_twisted_commutant` applies. -/
@[expose] public section
noncomputable section
namespace CartanDetection
namespace CoverCharacters
open Manifold TauCeti TauCeti.Lie Function Set Filter
open scoped Manifold ContDiff Topology
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] CoverIntegration.finiteDimensional_lie
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {U : CompactLie}
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G

section Character
variable (μ : LeftInvariantDerivation (model U.E) U.G →ₗ[ℝ] ℂ)
  (hAd : ∀ (g : U.G) (x : LeftInvariantDerivation (model U.E) U.G),
    μ (Ad (I := model U.E) g x) = μ x)
  (hper : ∀ x : LeftInvariantDerivation (model U.E) U.G, lieExp x = 1 → Complex.exp (μ x) = 1)

include hper in
theorem torus_inj {T : Subgroup U.G} (hT : IsMaximalTorus T) {x y : 𝔲}
    (hx : x ∈ lieSubalgebraOfSubgroup (I := model U.E) T)
    (hy : y ∈ lieSubalgebraOfSubgroup (I := model U.E) T) (h : lieExp x = lieExp y) :
    Complex.exp (μ x) = Complex.exp (μ y) := by
  have := hT.isTorus.isMulCommutative
  have hxy : ⁅x, y⁆ = 0 := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hx hy
  have h1 : lieExp (x - y) = 1 := by
    rw [sub_eq_add_neg, lieExp_add_of_lie_eq_zero (by rw [lie_neg, hxy, neg_zero]), lieExp_neg, h,
      mul_inv_cancel]
  have h2 := hper _ h1
  calc Complex.exp (μ x) = Complex.exp (μ (x - y) + μ y) := by rw [← map_add, sub_add_cancel]
    _ = Complex.exp (μ y) := by rw [Complex.exp_add, h2, one_mul]

include hAd hper in
/-- Well-definedness of `exp w ↦ e^{μ w}`. -/
theorem exp_wd {x x' : 𝔲} (h : lieExp x = lieExp x') :
    Complex.exp (μ x) = Complex.exp (μ x') := by
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := model U.E) (G := U.G)
  have hTc : IsClosed (T : Set U.G) := hT.isTorus.isClosed
  have := hT.isTorus.isMulCommutative
  obtain ⟨c, hc⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := model U.E) x
  obtain ⟨c', hc'⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := model U.E) x'
  set y := Ad (I := model U.E) c x with hy
  set y' := Ad (I := model U.E) c' x' with hy'
  set x₁ := Ad (I := model U.E) c' x with hx₁
  have hx₁y' : lieExp x₁ = lieExp y' := by
    rw [hx₁, hy', ← conj_lieExp, ← conj_lieExp, h]
  let m := c' * c⁻¹
  have hmy : Ad (I := model U.E) m y = x₁ := by
    have h1 : Ad (I := model U.E) (m * c) x =
        Ad (I := model U.E) m (Ad (I := model U.E) c x) := by rw [Ad_mul]; rfl
    rw [hy, ← h1, show m * c = c' by simp [m]]
  let K : Subgroup U.G := Subgroup.centralizer ({lieExp x₁} : Set U.G)
  have hK : IsClosed (K : Set U.G) := Set.isClosed_centralizer _
  have hTK : T ≤ K := by
    intro t ht
    rw [Subgroup.mem_centralizer_singleton_iff, hx₁y']
    have h1 : lieExp y' ∈ T := lieExp_mem_of_mem_lieSubalgebraOfSubgroup hTc hc'
    exact (congrArg Subtype.val (mul_comm' (⟨t, ht⟩ : T) ⟨_, h1⟩))
  have hgK : T.map (MulAut.conj m).toMonoidHom ≤ K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, ← hmy, ← conj_lieExp, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    have h1 : lieExp y ∈ T := lieExp_mem_of_mem_lieSubalgebraOfSubgroup hTc hc
    have h2 : t * lieExp y = lieExp y * t := congrArg Subtype.val (mul_comm' (⟨t, ht⟩ : T) ⟨_, h1⟩)
    calc m * t * m⁻¹ * (m * lieExp y * m⁻¹) = m * (t * lieExp y) * m⁻¹ := by group
      _ = m * (lieExp y * t) * m⁻¹ := by rw [h2]
      _ = m * lieExp y * m⁻¹ * (m * t * m⁻¹) := by group
  obtain ⟨k, hk, hn⟩ := hT.exists_mem_connectedComponentIn_mul_mem_normalizer_of_le (model U.E)
    hK hTK hgK
  have hy'' : Ad (I := model U.E) (k * m) y ∈ lieSubalgebraOfSubgroup (I := model U.E) T :=
    (mem_lieSubalgebraOfSubgroup hTc).mpr
      (lieExp_smul_Ad_mem hn ((mem_lieSubalgebraOfSubgroup hTc).mp hc))
  have hkm : Ad (I := model U.E) (k * m) y = Ad (I := model U.E) k x₁ := by
    rw [Ad_mul, LieEquiv.trans_apply, hmy]
  have hkK : k ∈ K := connectedComponentIn_subset _ _ hk
  have hexp : lieExp (Ad (I := model U.E) (k * m) y) = lieExp y' := by
    rw [hkm, ← conj_lieExp, ← hx₁y']
    have := Subgroup.mem_centralizer_singleton_iff.mp hkK
    rw [this]; group
  have h1 := torus_inj μ hper hT hy'' hc' hexp
  rwa [hAd, hy, hAd, hy', hAd] at h1

open Classical in
/-- The candidate character on the identity component: `exp w ↦ e^{μ w}`. -/
def charFun (g : U.G) : ℂ :=
  if h : g ∈ connectedComponent (1 : U.G) then
    Complex.exp (μ (CoverIntegration.exists_lieExp_eq U h).choose) else 1

include hAd hper

theorem charFun_lieExp (x : 𝔲) : charFun μ (lieExp x) = Complex.exp (μ x) := by
  have h := lieExp_mem_connectedComponent_one (I := model U.E) x
  unfold charFun
  simp only [h, ↓reduceDIte]
  exact exp_wd μ hAd hper (CoverIntegration.exists_lieExp_eq U h).choose_spec

theorem charFun_conj (k : U.G) {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) :
    charFun μ (k * g * k⁻¹) = charFun μ g := by
  obtain ⟨x, rfl⟩ := CoverIntegration.exists_lieExp_eq U hg
  rw [conj_lieExp, charFun_lieExp μ hAd hper, charFun_lieExp μ hAd hper, hAd]

theorem charFun_torus_mul {T : Subgroup U.G} (hT : IsTorus T) {a b : U.G} (ha : a ∈ T)
    (hb : b ∈ T) : charFun μ (a * b) = charFun μ a * charFun μ b := by
  have := hT.isMulCommutative
  rw [← SetLike.mem_coe, ← hT.image_lieExp_lieSubalgebraOfSubgroup (I := model U.E)] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have hxy : ⁅x, y⁆ = 0 := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hx hy
  rw [← lieExp_add_of_lie_eq_zero hxy, charFun_lieExp μ hAd hper, charFun_lieExp μ hAd hper,
    charFun_lieExp μ hAd hper, map_add, Complex.exp_add]

omit hAd hper in
theorem exists_torus_mem {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) :
    ∃ T : Subgroup U.G, IsMaximalTorus T ∧ g ∈ T := by
  obtain ⟨x, rfl⟩ := CoverIntegration.exists_lieExp_eq U hg
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := model U.E) (G := U.G)
  obtain ⟨c, hc⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := model U.E) x
  refine ⟨T.map (MulAut.conj c⁻¹).toMonoidHom, hT.map_conj c⁻¹, ?_⟩
  refine ⟨_, lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed hc, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← conj_lieExp]
  group

/-- Multiplicativity on pairs `(g, exp v)` with `Ad g v = v`. -/
theorem charFun_mul_fixed {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) {v : 𝔲}
    (hv : Ad (I := model U.E) g v = v) :
    charFun μ (g * lieExp v) = charFun μ g * Complex.exp (μ v) := by
  obtain ⟨T, hT, hgT⟩ := exists_torus_mem hg
  let K : Subgroup U.G := Subgroup.centralizer ({g} : Set U.G)
  have hK : IsClosed (K : Set U.G) := Set.isClosed_centralizer _
  have := hT.isTorus.isMulCommutative
  have hTK : T ≤ K := fun t ht => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg Subtype.val (mul_comm' (⟨t, ht⟩ : T) ⟨g, hgT⟩)
  let ξ := leftInvariantDerivationEquivGroupLieAlgebra (I := model U.E) (G := U.G)
    BoundarylessManifold.isInteriorPoint v
  have hξ (t : ℝ) : mulInvariantExp (I := model U.E) (G := U.G) (t • ξ) = lieExp (t • v) := by
    rw [lieExp_eq_mulInvariantExp, map_smul]
  let S := closedOneParameterSubgroup (I := model U.E) (G := U.G) ξ
  have hS : IsTorus S := isTorus_closedOneParameterSubgroup ξ
  have hSK : S ≤ K := (closedOneParameterSubgroup_le hK).mpr fun t => by
    rw [hξ, Subgroup.mem_centralizer_singleton_iff]
    have h1 : g * lieExp (t • v) * g⁻¹ = lieExp (t • v) := by rw [conj_lieExp, map_smul, hv]
    calc lieExp (t • v) * g = (g * lieExp (t • v) * g⁻¹) * g := by rw [h1]
      _ = g * lieExp (t • v) := by group
  obtain ⟨c, hcK, hc⟩ : ∃ c ∈ K, S.map (MulAut.conj c).toMonoidHom ≤ T := by
    let L := (lieSubalgebraOfSubgroup (I := model U.E) K).toSubmodule
    obtain ⟨d⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := model U.E) (K := K) hK
    let _ : ChartedSpace L K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, L) ∞ K := d.lieGroup
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    obtain ⟨c, hc⟩ := (hT.subgroupOf hTK).exists_map_conj_le 𝓘(ℝ, L) (hS.subgroupOf hSK)
    refine ⟨c, c.2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hmem : MulAut.conj c ⟨s, hSK hs⟩ ∈ T.subgroupOf K := hc ⟨_, hs, rfl⟩
    exact hmem
  have hvS : lieExp v ∈ S := by
    have := mulInvariantExp_smul_mem_closedOneParameterSubgroup (I := model U.E) ξ 1
    rwa [hξ, one_smul] at this
  have hct : c * lieExp v * c⁻¹ ∈ T := hc ⟨_, hvS, rfl⟩
  have hcg : c * g * c⁻¹ = g := by
    have := Subgroup.mem_centralizer_singleton_iff.mp hcK
    rw [this.eq]; group
  have hmem : g * lieExp v ∈ connectedComponent (1 : U.G) :=
    (Subgroup.connectedComponentOfOne U.G).mul_mem hg (lieExp_mem_connectedComponent_one _)
  calc charFun μ (g * lieExp v) = charFun μ (c * (g * lieExp v) * c⁻¹) :=
        (charFun_conj μ hAd hper c hmem).symm
    _ = charFun μ (g * (c * lieExp v * c⁻¹)) := by
        congr 1
        calc c * (g * lieExp v) * c⁻¹ = (c * g * c⁻¹) * (c * lieExp v * c⁻¹) := by group
          _ = _ := by rw [hcg]
    _ = charFun μ g * charFun μ (c * lieExp v * c⁻¹) := charFun_torus_mul μ hAd hper hT.isTorus hgT hct
    _ = charFun μ g * Complex.exp (μ v) := by rw [conj_lieExp, charFun_lieExp μ hAd hper, hAd]

end Character

/-! ### Local structure near an arbitrary point -/

section Local
variable (μ : LeftInvariantDerivation (model U.E) U.G →ₗ[ℝ] ℂ)
  (hAd : ∀ (g : U.G) (x : LeftInvariantDerivation (model U.E) U.G),
    μ (Ad (I := model U.E) g x) = μ x)
  (hper : ∀ x : LeftInvariantDerivation (model U.E) U.G, lieExp x = 1 → Complex.exp (μ x) = 1)

/-- The representative of the local Baker–Campbell–Hausdorff law. -/
def bch (q : LeftInvariantDerivation (model U.E) U.G × LeftInvariantDerivation (model U.E) U.G) :
    LeftInvariantDerivation (model U.E) U.G :=
  lieLog (I := model U.E) (lieExp q.1 * lieExp q.2)

theorem bch_zero : bch (U := U) ((0 : 𝔲), (0 : 𝔲)) = 0 := by
  simp [bch]

theorem hasStrictFDerivAt_bch : HasStrictFDerivAt (bch (U := U))
    (ContinuousLinearMap.fst ℝ 𝔲 𝔲 + ContinuousLinearMap.snd ℝ 𝔲 𝔲) ((0 : 𝔲), (0 : 𝔲)) := by
  exact (contDiffAt_lieLocalBCH_representative (I := model U.E) (G := U.G)).hasStrictFDerivAt
    (hasFDerivAt_lieLocalBCH_representative (I := model U.E) (G := U.G)) (by simp)

theorem eventually_lieExp_bch : ∀ᶠ q in 𝓝 ((0 : 𝔲), (0 : 𝔲)),
    lieExp (bch (U := U) q) = lieExp q.1 * lieExp q.2 := by
  have hexp := (contMDiff_lieExp (I := model U.E) (G := U.G)).continuous
  have hc : Continuous fun q : 𝔲 × 𝔲 => lieExp q.1 * lieExp q.2 :=
    (hexp.comp continuous_fst).mul (hexp.comp continuous_snd)
  have ht : Tendsto (fun q : 𝔲 × 𝔲 => lieExp q.1 * lieExp q.2) (𝓝 (0, 0)) (𝓝 1) := by
    simpa using hc.tendsto ((0 : 𝔲), (0 : 𝔲))
  exact ht.eventually (eventually_lieExp_lieLog (I := model U.E) (G := U.G))

/-- The linear map `1 - Ad (g⁻¹)`. -/
def defect (g : U.G) : 𝔲 →ₗ[ℝ] 𝔲 :=
  LinearMap.id - (Ad (I := model U.E) g⁻¹).toLinearEquiv.toLinearMap

theorem defect_apply (g : U.G) (x : 𝔲) : defect g x = x - Ad (I := model U.E) g⁻¹ x := rfl

/-- `1 - Ad (g⁻¹)` has no Jordan block at `1`: its kernel meets its range trivially, since
the orbit of `Ad` is bounded. -/
theorem eq_zero_of_mem_ker_range (g : U.G) {v : 𝔲} (hv : v ∈ LinearMap.ker (defect g))
    (hr : v ∈ LinearMap.range (defect g)) : v = 0 := by
  obtain ⟨z, rfl⟩ := hr
  have hAv : Ad (I := model U.E) g⁻¹ (defect g z) = defect g z :=
    (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)).symm
  have hAz : Ad (I := model U.E) g⁻¹ z = z - defect g z := by rw [defect_apply]; abel
  have hpow : ∀ n : ℕ, Ad (I := model U.E) (g⁻¹ ^ n) z = z - (n : ℝ) • defect g z := by
    intro n
    induction n with
    | zero => simp [Ad_one]
    | succ n ih =>
      rw [pow_succ', Ad_mul, LieEquiv.trans_apply, ih, map_sub, map_smul, hAz, hAv]
      push_cast
      rw [add_smul, one_smul]
      abel
  have hcont : Continuous fun h : U.G => Ad (I := model U.E) h z :=
    (contMDiff_Ad_apply (I := model U.E) (G := U.G)).continuous.comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_range hcont).isBounded.exists_norm_le
  set v := defect g z
  have hb : ∀ n : ℕ, (n : ℝ) * ‖v‖ ≤ M + ‖z‖ := fun n => by
    have h1 := hM _ ⟨g⁻¹ ^ n, rfl⟩
    simp only at h1
    rw [hpow] at h1
    calc (n : ℝ) * ‖v‖ = ‖(n : ℝ) • v‖ := by rw [norm_smul, Real.norm_natCast]
      _ = ‖z - (z - (n : ℝ) • v)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖z - (n : ℝ) • v‖ := norm_sub_le _ _
      _ ≤ M + ‖z‖ := by linarith
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖z‖) / ‖v‖)
  rw [div_lt_iff₀ hpos] at hn
  linarith [hb n]

/-- The linear map `(z, v) ↦ (1 - Ad g⁻¹) z + v` on `range × ker`. -/
def isoLin (g : U.G) :
    (LinearMap.range (defect g) × LinearMap.ker (defect g)) →ₗ[ℝ] 𝔲 :=
  ((defect g).comp (LinearMap.range (defect g)).subtype).coprod
    (LinearMap.ker (defect g)).subtype

theorem isoLin_apply (g : U.G) (p : LinearMap.range (defect g) × LinearMap.ker (defect g)) :
    isoLin g p = defect g p.1 + p.2 := rfl

theorem isoLin_injective (g : U.G) : Injective (isoLin g) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  rw [isoLin_apply] at hp
  have h1 : defect g p.1 = 0 := by
    refine eq_zero_of_mem_ker_range g ?_ ⟨p.1, rfl⟩
    rw [eq_neg_of_add_eq_zero_left hp]
    exact neg_mem p.2.2
  have h2 : (p.2 : 𝔲) = 0 := by rw [h1, zero_add] at hp; exact hp
  have h3 : (p.1 : 𝔲) = 0 := eq_zero_of_mem_ker_range g (LinearMap.mem_ker.mpr h1) p.1.2
  exact Prod.ext (Subtype.ext h3) (Subtype.ext h2)

/-- The linear isomorphism `range × ker ≃ 𝔲`. -/
def iso (g : U.G) :
    (LinearMap.range (defect g) × LinearMap.ker (defect g)) ≃L[ℝ] 𝔲 :=
  ((isoLin g).linearEquivOfInjective (isoLin_injective g) (by
    rw [Module.finrank_prod]; exact LinearMap.finrank_range_add_finrank_ker _)).toContinuousLinearEquiv

theorem iso_apply (g : U.G) (p : LinearMap.range (defect g) × LinearMap.ker (defect g)) :
    iso g p = defect g p.1 + p.2 := rfl

section
variable (g : U.G)
set_option synthInstance.maxHeartbeats 400000
local notation "R" => LinearMap.range (defect g)
local notation "Kr" => LinearMap.ker (defect g)

/-- The inner linear map of `theta`. -/
def innerJ : (R × Kr) →L[ℝ] 𝔲 × 𝔲 :=
  LinearMap.toContinuousLinearMap
    ((-((Ad (I := model U.E) g⁻¹).toLinearEquiv.toLinearMap ∘ₗ
      ((LinearMap.range (defect g)).subtype ∘ₗ LinearMap.fst ℝ R Kr))).prod
      ((LinearMap.ker (defect g)).subtype ∘ₗ LinearMap.snd ℝ R Kr))

/-- The first coordinate, as a map to `𝔲`. -/
def innerK : (R × Kr) →L[ℝ] 𝔲 :=
  LinearMap.toContinuousLinearMap ((LinearMap.range (defect g)).subtype ∘ₗ LinearMap.fst ℝ R Kr)

/-- The local parametrisation `(z, v) ↦ log (g⁻¹ exp(-z) g exp v exp z)`. -/
def theta (p : R × Kr) : 𝔲 := bch (bch (innerJ g p), innerK g p)

theorem theta_eq : theta g = fun p => bch (bch (innerJ g p), innerK g p) := rfl

theorem innerJ_apply (p : R × Kr) :
    innerJ g p = (-(Ad (I := model U.E) g⁻¹ (p.1 : 𝔲)), (p.2 : 𝔲)) := rfl

theorem innerK_apply (p : R × Kr) : innerK g p = (p.1 : 𝔲) := rfl

theorem theta_zero : theta g 0 = 0 := by
  simp [theta, bch]

theorem hasStrictFDerivAt_theta :
    HasStrictFDerivAt (theta g) ((iso g : (R × Kr) →L[ℝ] 𝔲)) 0 := by
  have hb1 : HasStrictFDerivAt (bch (U := U))
      (ContinuousLinearMap.fst ℝ 𝔲 𝔲 + ContinuousLinearMap.snd ℝ 𝔲 𝔲) (innerJ g 0) := by
    rw [map_zero, ← Prod.mk_zero_zero]; exact hasStrictFDerivAt_bch
  have h1 := hb1.comp (0 : R × Kr) (innerJ g).hasStrictFDerivAt
  have h2 := h1.prodMk (innerK g).hasStrictFDerivAt
  have he : (bch (U := U) (innerJ g 0), innerK g 0) = ((0 : 𝔲), (0 : 𝔲)) := by
    rw [map_zero, map_zero, ← Prod.mk_zero_zero, bch_zero]
  have hb2 : HasStrictFDerivAt (bch (U := U))
      (ContinuousLinearMap.fst ℝ 𝔲 𝔲 + ContinuousLinearMap.snd ℝ 𝔲 𝔲)
      (bch (U := U) (innerJ g 0), innerK g 0) := by
    rw [he]; exact hasStrictFDerivAt_bch
  have h3 := hb2.comp (0 : R × Kr) h2
  rw [theta_eq]
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  change (-(Ad (I := model U.E) g⁻¹ (p.1 : 𝔲)) + p.2) + p.1 = iso g p
  rw [iso_apply, defect_apply]
  abel

theorem eventually_lieExp_theta : ∀ᶠ p in 𝓝 (0 : R × Kr),
    lieExp (theta g p) = lieExp (-(Ad (I := model U.E) g⁻¹ (p.1 : 𝔲))) * lieExp (p.2 : 𝔲) *
      lieExp (p.1 : 𝔲) := by
  have hJ : Tendsto (innerJ g) (𝓝 0) (𝓝 ((0 : 𝔲), (0 : 𝔲))) := by
    have := (innerJ g).continuous.tendsto 0
    rwa [map_zero, ← Prod.mk_zero_zero] at this
  have hK : Tendsto (innerK g) (𝓝 0) (𝓝 0) := by
    have := (innerK g).continuous.tendsto 0
    rwa [map_zero] at this
  have hb : Tendsto (fun p => bch (U := U) (innerJ g p)) (𝓝 0) (𝓝 0) := by
    have := (hasStrictFDerivAt_bch (U := U)).continuousAt.tendsto.comp hJ
    rwa [bch_zero] at this
  have h1 := hJ.eventually (eventually_lieExp_bch (U := U))
  have h2 := (hb.prodMk_nhds hK).eventually (eventually_lieExp_bch (U := U))
  filter_upwards [h1, h2] with p hp1 hp2
  rw [theta_eq]
  simp only at hp1 hp2 ⊢
  rw [hp2, hp1]
  rfl

end

include hAd hper

/-- The derivative of the candidate character along left-invariant directions. -/
theorem hasDerivAt_charFun {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) (u : 𝔲) :
    HasDerivAt (fun s : ℝ => charFun μ (g * lieExp (s • u))) (charFun μ g * μ u) 0 := by
  have hΘ := hasStrictFDerivAt_theta g
  have hΘ0 := theta_zero g
  set ψ := hΘ.localInverse (theta g) (iso g) 0
  have hψ : HasStrictFDerivAt ψ ((iso g).symm : 𝔲 →L[ℝ] _) 0 := by
    have := hΘ.to_localInverse; rwa [hΘ0] at this
  have hright : ∀ᶠ y in 𝓝 (0 : 𝔲), theta g (ψ y) = y := by
    have := hΘ.eventually_right_inverse; rwa [hΘ0] at this
  have hψ0 : ψ 0 = 0 := by
    have := hΘ.localInverse_apply_image; rwa [hΘ0] at this
  have hsu : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) := tendsto_id.smul_const u
    rwa [zero_smul] at h
  have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have := hψ.continuousAt.tendsto; rwa [hψ0] at this
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), charFun μ (g * lieExp (s • u)) =
      charFun μ g * Complex.exp (μ ((ψ (s • u)).2 : 𝔲)) := by
    filter_upwards [hsu.eventually hright, (hψc.comp hsu).eventually (eventually_lieExp_theta g)]
      with s h1 h2
    simp only [Function.comp_apply] at h2
    set p := ψ (s • u)
    rw [h1] at h2
    rw [h2]
    have hv : Ad (I := model U.E) g (p.2 : 𝔲) = p.2 := by
      have h0 : (p.2 : 𝔲) - Ad (I := model U.E) g⁻¹ p.2 = 0 := LinearMap.mem_ker.mp p.2.2
      have h3 : Ad (I := model U.E) g⁻¹ (p.2 : 𝔲) = p.2 := (sub_eq_zero.mp h0).symm
      calc Ad (I := model U.E) g (p.2 : 𝔲) = Ad (I := model U.E) g (Ad (I := model U.E) g⁻¹ p.2) := by
            rw [h3]
        _ = Ad (I := model U.E) (g * g⁻¹) p.2 := by rw [Ad_mul]; rfl
        _ = p.2 := by rw [mul_inv_cancel, Ad_one]; rfl
    have hkey : g * (lieExp (-(Ad (I := model U.E) g⁻¹ (p.1 : 𝔲))) * lieExp (p.2 : 𝔲) *
        lieExp (p.1 : 𝔲)) =
        lieExp (-(p.1 : 𝔲)) * (g * lieExp (p.2 : 𝔲)) * (lieExp (-(p.1 : 𝔲)))⁻¹ := by
      rw [← map_neg, ← conj_lieExp, lieExp_neg, inv_inv]
      group
    have hmem : g * lieExp (p.2 : 𝔲) ∈ connectedComponent (1 : U.G) :=
      (Subgroup.connectedComponentOfOne U.G).mul_mem hg (lieExp_mem_connectedComponent_one _)
    rw [hkey, charFun_conj μ hAd hper _ hmem, charFun_mul_fixed μ hAd hper hg hv]
  have hd1 : HasDerivAt (fun s : ℝ => ψ (s • u)) ((iso g).symm u) 0 := by
    have hsd : HasDerivAt (fun s : ℝ => s • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hsd (zero_smul ℝ u).symm
  let L : (LinearMap.range (defect g) × LinearMap.ker (defect g)) →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap μ).comp
      ((LinearMap.ker (defect g)).subtypeL.comp
        (ContinuousLinearMap.snd ℝ (LinearMap.range (defect g)) (LinearMap.ker (defect g))))
  have hd2 : HasDerivAt (fun s : ℝ => μ ((ψ (s • u)).2 : 𝔲)) (L ((iso g).symm u)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd1
  have hd3 := (hd2.cexp).const_mul (charFun μ g)
  have hval : μ ((ψ ((0 : ℝ) • u)).2 : 𝔲) = 0 := by rw [zero_smul, hψ0]; simp
  have hL : L ((iso g).symm u) = μ u := by
    set q := (iso g).symm u
    have hu : u = defect g q.1 + q.2 := by rw [← iso_apply, ContinuousLinearEquiv.apply_symm_apply]
    have h1 : μ (defect g q.1) = 0 := by rw [defect_apply, map_sub, hAd, sub_self]
    change μ (q.2 : 𝔲) = μ u
    conv_rhs => rw [hu]
    rw [map_add, h1, zero_add]
  rw [hval, Complex.exp_zero, one_mul, hL] at hd3
  exact hd3.congr_of_eventuallyEq hev

/-- Multiplicativity of the candidate character along one-parameter subgroups, by the ODE. -/
theorem charFun_mul_lieExp {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) (u : 𝔲) :
    charFun μ (g * lieExp u) = charFun μ g * Complex.exp (μ u) := by
  let F : ℝ → ℂ := fun s => charFun μ (g * lieExp (s • u))
  have hF : ∀ t, HasDerivAt F (F t * μ u) t := by
    intro t
    have hgt : g * lieExp (t • u) ∈ connectedComponent (1 : U.G) :=
      (Subgroup.connectedComponentOfOne U.G).mul_mem hg (lieExp_mem_connectedComponent_one _)
    have h := hasDerivAt_charFun μ hAd hper hgt u
    rw [← sub_self t] at h
    have h2 := h.comp_sub_const t t
    convert h2 using 1
    funext s
    simp only [F]
    rw [mul_assoc, ← lieExp_add_smul, add_sub_cancel]
  let H : ℝ → ℂ := fun s => F s * Complex.exp (-((s : ℂ) * μ u))
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -((s : ℂ) * μ u)) (-(1 * μ u)) t :=
      (((hasDerivAt_id t).ofReal_comp).mul_const (μ u)).neg
    have := (hF t).mul h1.cexp
    convert this using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt)
    (fun t => (hH t).deriv) 1 0
  simp only [H, F, one_smul, zero_smul, lieExp_zero, mul_one, Complex.ofReal_one,
    Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at hc
  rw [Complex.exp_neg] at hc
  have hne := Complex.exp_ne_zero (μ u)
  field_simp at hc
  rw [hc, mul_comm]

end Local

/-! ### The character -/

section Assembly
variable (μ : LeftInvariantDerivation (model U.E) U.G →ₗ[ℝ] ℂ)
  (hAd : ∀ (g : U.G) (x : LeftInvariantDerivation (model U.E) U.G),
    μ (Ad (I := model U.E) g x) = μ x)
  (hper : ∀ x : LeftInvariantDerivation (model U.E) U.G, lieExp x = 1 → Complex.exp (μ x) = 1)
include hAd hper

theorem charFun_mul {a b : U.G} (ha : a ∈ connectedComponent (1 : U.G))
    (hb : b ∈ connectedComponent (1 : U.G)) :
    charFun μ (a * b) = charFun μ a * charFun μ b := by
  obtain ⟨u, rfl⟩ := CoverIntegration.exists_lieExp_eq U hb
  rw [charFun_mul_lieExp μ hAd hper ha, charFun_lieExp μ hAd hper]

variable (z : U.G) (hzc : ∀ g, z * g = g * z) (hzz : z * z = 1)
  (hcomp : ∀ g : U.G, g ∈ connectedComponent (1 : U.G) ∨ z * g ∈ connectedComponent (1 : U.G))

open Classical in
/-- The extension of the candidate character to the `z`-translate of the identity component. -/
def charExt (g : U.G) : ℂ :=
  if g ∈ connectedComponent (1 : U.G) then charFun μ g else charFun μ (z * g)

omit hAd hper in
theorem charExt_of_mem {g : U.G} (hg : g ∈ connectedComponent (1 : U.G)) :
    charExt μ z g = charFun μ g := by
  simp [charExt, hg]

omit hAd hper in
theorem charExt_of_not_mem {g : U.G} (hg : g ∉ connectedComponent (1 : U.G)) :
    charExt μ z g = charFun μ (z * g) := by
  simp [charExt, hg]

include hzc hzz hcomp in
theorem charExt_mul (g h : U.G) : charExt μ z (g * h) = charExt μ z g * charExt μ z h := by
  let G0 := Subgroup.connectedComponentOfOne U.G
  have hG0 (x : U.G) : x ∈ G0 ↔ x ∈ connectedComponent (1 : U.G) := Iff.rfl
  by_cases hg : g ∈ connectedComponent (1 : U.G) <;> by_cases hh : h ∈ connectedComponent (1 : U.G)
  · rw [charExt_of_mem μ z hg, charExt_of_mem μ z hh, charExt_of_mem μ z (G0.mul_mem hg hh),
      charFun_mul μ hAd hper hg hh]
  · have hzh := (hcomp h).resolve_left hh
    have hgh : g * h ∉ connectedComponent (1 : U.G) := fun h' => hh (by
      have := G0.mul_mem (G0.inv_mem hg) h'
      rwa [inv_mul_cancel_left] at this)
    rw [charExt_of_mem μ z hg, charExt_of_not_mem μ z hh, charExt_of_not_mem μ z hgh,
      show z * (g * h) = g * (z * h) by rw [← mul_assoc, hzc g, mul_assoc],
      charFun_mul μ hAd hper hg hzh]
  · have hzg := (hcomp g).resolve_left hg
    have hgh : g * h ∉ connectedComponent (1 : U.G) := fun h' => hg (by
      have := G0.mul_mem h' (G0.inv_mem hh)
      rwa [mul_inv_cancel_right] at this)
    rw [charExt_of_not_mem μ z hg, charExt_of_mem μ z hh, charExt_of_not_mem μ z hgh,
      ← mul_assoc, charFun_mul μ hAd hper hzg hh]
  · have hzg := (hcomp g).resolve_left hg
    have hzh := (hcomp h).resolve_left hh
    have he : g * h = (z * g) * (z * h) := by
      rw [mul_assoc, ← mul_assoc g, ← hzc g, mul_assoc, ← mul_assoc z, hzz, one_mul]
    have hgh : g * h ∈ connectedComponent (1 : U.G) := he ▸ G0.mul_mem hzg hzh
    rw [charExt_of_not_mem μ z hg, charExt_of_not_mem μ z hh, charExt_of_mem μ z hgh, he,
      charFun_mul μ hAd hper hzg hzh]

theorem charExt_lieExp (x : 𝔲) : charExt μ z (lieExp x) = Complex.exp (μ x) := by
  rw [charExt_of_mem μ z (lieExp_mem_connectedComponent_one _), charFun_lieExp μ hAd hper]

include hzc hzz hcomp in
/-- The extended character as a monoid homomorphism. -/
def charHom : U.G →* ℂ where
  toFun := charExt μ z
  map_one' := by rw [← lieExp_zero (I := model U.E) (G := U.G), charExt_lieExp μ hAd hper z,
    map_zero, Complex.exp_zero]
  map_mul' := charExt_mul μ hAd hper z hzc hzz hcomp

theorem continuous_charHom : Continuous (charHom μ hAd hper z hzc hzz hcomp) := by
  refine continuous_of_continuousAt_one _ ?_
  have hl : ContinuousAt (lieLog (I := model U.E) (G := U.G)) 1 :=
    (contMDiffAt_lieLog_one (I := model U.E) (G := U.G)).continuousAt
  have hμ : Continuous μ := μ.continuous_of_finiteDimensional
  have hc : ContinuousAt (fun g : U.G => Complex.exp (μ (lieLog (I := model U.E) g))) 1 :=
    (Complex.continuous_exp.comp hμ).continuousAt.comp hl
  refine hc.congr ?_
  filter_upwards [eventually_lieExp_lieLog (I := model U.E) (G := U.G)] with g hg
  change Complex.exp (μ (lieLog (I := model U.E) g)) = charExt μ z g
  conv_rhs => rw [← hg]
  rw [charExt_lieExp μ hAd hper]

end Assembly

/-! ### Determinants of operator exponentials -/

section Determinant
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

open scoped Matrix.Norms.Operator in
/-- `det (exp A) = exp (tr A)` for operators on a finite-dimensional space. -/
theorem det_exp_op (A : V →L[ℂ] V) :
    LinearMap.det ((NormedSpace.exp A : V →L[ℂ] V) : V →ₗ[ℂ] V) =
      Complex.exp (LinearMap.trace ℂ V (A : V →ₗ[ℂ] V)) := by
  classical
  let b := Module.finBasis ℂ V
  let Φ : (V →L[ℂ] V) →+* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.comp
      ContinuousLinearMap.toLinearMapRingHom
  have hΦ : ∀ B, Φ B = LinearMap.toMatrix b b (B : V →ₗ[ℂ] V) := fun B => rfl
  have hc : Continuous Φ := by
    have := ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℂ : (V →L[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V))).continuous_of_finiteDimensional
    exact this
  rw [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℂ b, ← hΦ, ← hΦ,
    NormedSpace.map_exp Φ hc]
  have h := Matrix.det_exp (Φ A)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 3
  rfl

end Determinant

/-! ### Abelian integration -/

section Main
open CoverIntegration
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Abelian integration.** A real-linear functional `μ : 𝔲 → ℂ` on the identity tangent space
that vanishes on brackets and satisfies the period condition `exp w = 1 → e^{μ w} = 1` is the
differential of a continuous character, provided the group is the union of its identity component
and its translate by a central involution `z` (take `z = 1` for connected groups). -/
theorem exists_character (μ : U.E →ₗ[ℝ] ℂ) (hbr : ∀ a b, μ (groupBracket U a b) = 0)
    (z : U.G) (hzc : ∀ g, z * g = g * z) (hzz : z * z = 1)
    (hcomp : ∀ g : U.G, g ∈ connectedComponent (1 : U.G) ∨ z * g ∈ connectedComponent (1 : U.G))
    (hper : ∀ w, mulInvariantExp (I := model U.E) (G := U.G) w = 1 → Complex.exp (μ w) = 1) :
    ∃ χ : U.G →* ℂˣ, Continuous χ ∧
      ∀ w, (χ (mulInvariantExp (I := model U.E) (G := U.G) w) : ℂ) = Complex.exp (μ w) := by
  let ι := leftInvariantDerivationEquivGroupLieAlgebra (I := model U.E) (G := U.G)
    BoundarylessManifold.isInteriorPoint
  have hbr' : ∀ a b, μ (groupBracket U a b) = μ a * μ b - μ b * μ a := fun a b => by
    rw [hbr, mul_comm, sub_self]
  let δ := lieRepOf (U := U) μ hbr'
  have hδ (x : 𝔲) : δ x = μ (ι x) := lieRepOf_apply μ hbr' x
  let μ' : 𝔲 →ₗ[ℝ] ℂ := δ.toLinearMap
  have hzcen : z ∈ Subgroup.center U.G := Subgroup.mem_center_iff.mpr fun g => (hzc g).symm
  have hAd0 : ∀ g ∈ connectedComponent (1 : U.G), ∀ x, μ' (Ad (I := model U.E) g x) = μ' x := by
    intro g hg x
    obtain ⟨u, hu⟩ := exists_lift (d := δ) hg
    have h := (expGroup_le U δ hu).2 x
    change δ (Ad (I := model U.E) g x) = δ x
    rw [h, mul_right_comm, Units.mul_inv, one_mul]
  have hAd : ∀ g x, μ' (Ad (I := model U.E) g x) = μ' x := by
    intro g x
    rcases hcomp g with hg | hg
    · exact hAd0 g hg x
    · rw [← hAd0 _ hg x, Ad_mul, LieEquiv.trans_apply, Ad_apply_eq_self_of_mem_center hzcen]
  have hper' : ∀ x : 𝔲, lieExp x = 1 → Complex.exp (μ' x) = 1 := fun x hx => by
    change Complex.exp (δ x) = 1
    rw [hδ]
    exact hper _ (by rw [← lieExp_eq_mulInvariantExp]; exact hx)
  let χ := charHom μ' hAd hper' z hzc hzz hcomp
  have hc : Continuous χ := continuous_charHom μ' hAd hper' z hzc hzz hcomp
  refine ⟨χ.toHomUnits, ?_, fun w => ?_⟩
  · rw [Units.continuous_iff]
    refine ⟨hc, ?_⟩
    have : (fun g => ((χ.toHomUnits g)⁻¹ : ℂˣ) : U.G → ℂ) = fun g => χ g⁻¹ := by
      funext g; rw [← map_inv]; rfl
    rw [this]
    exact hc.comp continuous_inv
  · obtain ⟨x, rfl⟩ := ι.surjective w
    change χ (mulInvariantExp (ι x)) = _
    rw [← lieExp_eq_mulInvariantExp]
    change charExt μ' z (lieExp x) = _
    rw [charExt_lieExp μ' hAd hper', ← hδ]
    rfl

/-- The real form: for `λ` vanishing on brackets with periods in `2πℤ`, a continuous character
`χ` with `χ (exp w) = e^{i λ w}`. -/
theorem exists_character_real (lam : U.E →ₗ[ℝ] ℝ) (hbr : ∀ a b, lam (groupBracket U a b) = 0)
    (z : U.G) (hzc : ∀ g, z * g = g * z) (hzz : z * z = 1)
    (hcomp : ∀ g : U.G, g ∈ connectedComponent (1 : U.G) ∨ z * g ∈ connectedComponent (1 : U.G))
    (hper : ∀ w, mulInvariantExp (I := model U.E) (G := U.G) w = 1 →
      ∃ n : ℤ, lam w = 2 * Real.pi * n) :
    ∃ χ : U.G →* ℂˣ, Continuous χ ∧
      ∀ w, (χ (mulInvariantExp (I := model U.E) (G := U.G) w) : ℂ) =
        Complex.exp (Complex.I * lam w) := by
  let μ : U.E →ₗ[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.toLinearMap.comp lam)
  have hμ (w : U.E) : μ w = Complex.I * lam w := rfl
  obtain ⟨χ, hc, hχ⟩ := exists_character μ (fun a b => by
      change Complex.I * ((lam (groupBracket U a b) : ℝ) : ℂ) = 0
      rw [hbr]; simp) z hzc hzz hcomp
    (fun w hw => by
      obtain ⟨n, hn⟩ := hper w hw
      change Complex.exp (Complex.I * ((lam w : ℝ) : ℂ)) = 1
      rw [hn, ← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring)
  exact ⟨χ, hc, fun w => hχ w⟩

end Main

/-! ### Irreducible representations of the spin cover -/

section Irreducible
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The determinant on operator units. -/
def detUnits : (V →L[ℂ] V)ˣ →* ℂˣ :=
  Units.map (LinearMap.det.comp ContinuousLinearMap.toLinearMapRingHom.toMonoidHom)

omit [FiniteDimensional ℂ V] in
theorem detUnits_apply (u : (V →L[ℂ] V)ˣ) :
    (detUnits u : ℂ) = LinearMap.det ((u : V →L[ℂ] V) : V →ₗ[ℂ] V) := rfl

omit [FiniteDimensional ℂ V] in
/-- The trace of an operator-valued linear map. -/
def traceFun {E : Type} [AddCommGroup E] [Module ℝ E] (d : E →ₗ[ℝ] (V →L[ℂ] V)) : E →ₗ[ℝ] ℂ :=
  ((LinearMap.trace ℂ V).restrictScalars ℝ).comp
    (((ContinuousLinearMap.coeLM ℂ : (V →L[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V)).restrictScalars ℝ).comp d)

omit [FiniteDimensional ℂ V] in
theorem traceFun_apply {E : Type} [AddCommGroup E] [Module ℝ E] (d : E →ₗ[ℝ] (V →L[ℂ] V))
    (w : E) : traceFun d w = LinearMap.trace ℂ V (d w : V →ₗ[ℂ] V) := rfl

/-- **Schur's lemma** for an irreducible family of operators. -/
theorem commutant_scalar {E : Type} (d : E → (V →L[ℂ] V))
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, d a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (u : V →L[ℂ] V) (hu : ∀ a, Commute u (d a)) : ∃ c : ℂ, u = c • 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (u : V →ₗ[ℂ] V)
    let W := Module.End.eigenspace (u : V →ₗ[ℂ] V) c
    have hW : ∀ a, ∀ v ∈ W, d a v ∈ W := by
      intro a v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have h1 : u (d a v) = d a (u v) := congrArg (fun A : V →L[ℂ] V => A v) (hu a).eq
      change u (d a v) = c • d a v
      rw [h1]
      change d a ((u : V →ₗ[ℂ] V) v) = _
      rw [hv, map_smul]
    rcases hirr W hW with h | h
    · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
    · refine ⟨c, ContinuousLinearMap.ext fun v => ?_⟩
      have hv : v ∈ W := h ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hv
      simpa using hv

/-- The determinant-one commutant of an irreducible family is finite. -/
theorem finite_detOne_commutant {E : Type} (d : E → (V →L[ℂ] V))
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, d a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    {u : (V →L[ℂ] V)ˣ | detUnits u = 1 ∧ ∀ a, Commute (u : V →L[ℂ] V) (d a)}.Finite := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton (V →L[ℂ] V) :=
      ⟨fun a b => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
    exact Set.subsingleton_of_subsingleton.finite
  · have hn : 0 < Module.finrank ℂ V := Module.finrank_pos
    let T : Set (V →L[ℂ] V) := (fun c : ℂ => c • (1 : V →L[ℂ] V)) ''
      ((Polynomial.nthRoots (Module.finrank ℂ V) (1 : ℂ)).toFinset : Set ℂ)
    have hT : T.Finite := (Finset.finite_toSet _).image _
    refine (hT.subset ?_).of_finite_image Units.val_injective.injOn
    rintro _ ⟨u, ⟨hdet, hu⟩, rfl⟩
    obtain ⟨c, hc⟩ := commutant_scalar d hirr u hu
    refine ⟨c, ?_, hc.symm⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    have h1 := congrArg Units.val hdet
    rw [detUnits_apply, hc] at h1
    simpa [LinearMap.det_smul] using h1

/-- **Integration of irreducible representations of the spin cover.** For an irreducible
skew-Hermitian Lie algebra representation satisfying the period conditions, the countability
hypothesis of `integrate_cover_of_countable` holds: the character of `tr ∘ d` matches the
determinant of the operator exponentials, and the determinant-one commutant is finite. -/
theorem integrate_cover_irreducible {X : SymmetricSpace} (P : Presentation X) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (d : (spinCover P).H.E →ₗ[ℝ] (V →L[ℂ] V))
    (hbr : ∀ a b, d (groupBracket (spinCover P).H a b) = d a * d b - d b * d a)
    (hskew : ∀ a v w, inner ℂ (d a v) w = -inner ℂ v (d a w))
    (hint : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 →
      NormedSpace.exp (d w) = 1)
    (hz : ∀ w, mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
      (spinCover P).z → NormedSpace.exp (d w) = -1)
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, d a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ ρ : UnitaryRep (spinCover P).H, ρ.act (spinCover P).z = -1 ∧
      ∃ e : V ≃L[ℂ] ρ.V, ∀ w v, repD ρ w (e v) = e (d w v) := by
  refine CoverIntegration.integrate_cover_of_countable P V d hbr hskew hint hz ?_
  have htr : ∀ a b, traceFun d (groupBracket (spinCover P).H a b) = 0 := fun a b => by
    rw [traceFun_apply, hbr, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_mul,
      ContinuousLinearMap.toLinearMap_mul, map_sub, LinearMap.trace_mul_comm, sub_self]
  obtain ⟨χ, -, hχ⟩ := exists_character (traceFun d) htr (spinCover P).z
    (CoverIntegration.cover_z_mul_comm P) (CoverIntegration.cover_z_mul_self P)
    (CoverIntegration.cover_component P) (fun w hw => by
      change Complex.exp (LinearMap.trace ℂ V (d w : V →ₗ[ℂ] V)) = 1
      rw [← det_exp_op, hint w hw]
      simp)
  refine CoverIntegration.countable_of_twisted_commutant d hbr χ detUnits (fun w => ?_)
    (finite_detOne_commutant d hirr)
  apply Units.ext
  refine (?_ : _ = Complex.exp (traceFun d w)).trans (hχ w).symm
  rw [detUnits_apply, expUnit_coe, det_exp_op, traceFun_apply]

end Irreducible

end CoverCharacters
end CartanDetection

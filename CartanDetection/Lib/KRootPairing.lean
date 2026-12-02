module
public import CartanDetection.Lib.WeylInvariance
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.RootSystem.BaseExists
public import Mathlib.LinearAlgebra.RootSystem.BaseChange
public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! Integrality and reducedness of the roots of `K`, via `sl₂`-triples in the complexification
of `𝔨`, and the resulting anti-invariance of the Weyl denominator under simple reflections. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Generic `sl₂` facts for endomorphism algebras -/

namespace Sl2Gen
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {H e f : Module.End ℂ M}

/-- Raising an eigenvector of `h` until it is killed produces a primitive vector. -/
theorem exists_primitive (t : IsSl2Triple H e f) {m : M} (hm : m ≠ 0) {μ : ℂ}
    (hμ : H m = μ • m) : ∃ n : ℕ, t.HasPrimitiveVectorWith ((e ^ n) m) (μ + 2 * n) := by
  have hμ' : ⁅H, m⁆ = μ • m := hμ
  have heig (n : ℕ) : H ((e ^ n) m) = (μ + 2 * n) • (e ^ n) m :=
    t.lie_h_pow_toEnd_e hμ' n
  have h_exists_zero : ∃ k, (e ^ k) m = 0 := by
    by_contra! contra
    let evals (n : ℕ) : ℂ := μ + 2 * (n : ℂ)
    have h_inj : Function.Injective evals := fun a b hab => by
      simpa [evals, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range evals) : H.HasEigenvector ν ((e ^ ν.property.choose) m) := by
      refine ⟨?_, contra _⟩
      rw [Module.End.mem_eigenspace_iff, heig]
      exact congrArg (· • (e ^ ν.property.choose) m) ν.property.choose_spec
    have _i := (H.eigenvectors_linearIndependent (Set.range evals) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨n, hn_ne, hn_zero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (e ^ k) m = 0) (by simpa using hm) h_exists_zero
  refine ⟨n, hn_ne, heig n, ?_⟩
  change e ((e ^ n) m) = 0
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact hn_zero

/-- In a finite-dimensional representation, the eigenvalues of `h` are integers. -/
theorem eigenvalue_int (t : IsSl2Triple H e f) {m : M} (hm : m ≠ 0) {μ : ℂ}
    (hμ : H m = μ • m) : ∃ k : ℤ, μ = k := by
  obtain ⟨n, hP⟩ := exists_primitive t hm hμ
  obtain ⟨N, hN⟩ := hP.exists_nat
  exact ⟨N - 2 * n, by push_cast; linear_combination hN⟩

/-- If `e` and `f` shift the joint eigenvalues of a commuting family `D` by `±a`, and `e` kills the
`a`-eigenspace, then `2a` is not a joint eigenvalue on an `h`-eigenvector of eigenvalue `4`. -/
theorem no_double_weight (t : IsSl2Triple H e f) {ι : Type*} (D : ι → Module.End ℂ M)
    (a : ι → ℂ) (hDe : ∀ i, D i * e = e * D i + a i • e)
    (hDf : ∀ i, D i * f = f * D i - a i • f)
    (hker : ∀ m : M, (∀ i, D i m = a i • m) → e m = 0)
    {v : M} (hv : v ≠ 0) (hvD : ∀ i, D i v = (2 * a i) • v) (hvH : H v = (4 : ℂ) • v) :
    False := by
  obtain ⟨n, hP⟩ := exists_primitive t hv hvH
  obtain ⟨N, hN⟩ := hP.exists_nat
  have hN' : N = 4 + 2 * n := by exact_mod_cast hN.symm
  have hwe (k : ℕ) (i : ι) : D i ((e ^ k) v) = ((2 + k) * a i) • (e ^ k) v := by
    induction k with
    | zero => simpa using hvD i
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp (D i), hDe, LinearMap.add_apply,
        mul_apply_eq_comp, ih, LinearMap.smul_apply, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  set w0 := (e ^ n) v with hw0
  have hwf (k : ℕ) (i : ι) : D i ((f ^ k) w0) = ((2 + n - k) * a i) • (f ^ k) w0 := by
    induction k with
    | zero => simpa [hw0] using hwe n i
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp (D i), hDf, LinearMap.sub_apply,
        mul_apply_eq_comp, ih, LinearMap.smul_apply, map_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have hk : e ((f ^ (n + 1)) w0) = 0 := hker _ fun i => by
    rw [hwf]
    congr 1
    push_cast
    ring
  have h1 := hP.lie_e_pow_succ_toEnd_f n
  have h2 := hP.pow_toEnd_f_ne_zero_of_eq_nat hN (i := n) (by omega)
  change e ((f ^ (n + 1)) w0) = _ at h1
  change (f ^ n) w0 ≠ 0 at h2
  rw [hk, eq_comm, smul_eq_zero] at h1
  refine h1.elim (fun h => ?_) h2
  have : ((n : ℂ) + 1) * (4 + 2 * n - n) = ((n + 1) * (4 + n) : ℕ) := by push_cast; ring
  rw [this, Nat.cast_eq_zero] at h
  exact absurd h (Nat.mul_ne_zero (Nat.succ_ne_zero n) (by omega))

end Sl2Gen

/-! ### Multiplicity one of the root planes of `𝔨` -/

open ExpAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} {P : Presentation X}

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset
local notation "Rts" => adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1)

theorem gb_eq_bracketForm (u v : P.group.E) : groupBracket P.group u v = bracketForm P u v := rfl

theorem gb_add_right (u v w : P.group.E) :
    groupBracket P.group u (v + w) = groupBracket P.group u v + groupBracket P.group u w := by
  rw [gb_eq_bracketForm, map_add]
  rfl

theorem gb_add_left (u v w : P.group.E) :
    groupBracket P.group (u + v) w = groupBracket P.group u w + groupBracket P.group v w := by
  rw [gb_eq_bracketForm, map_add]
  rfl

theorem mem_Phi_iff (β : Weight P) : β ∈ Φ ↔ β ∈ Rts ∧ 0 < β (chamberPoint P) :=
  (positiveRootsK_finite P).mem_toFinset

/-- A rotation pair of speed `α` inside `𝔨` lies in the root plane of `α`. -/
theorem RootFrame.pair_eq (R : RootFrame P) (α : Φ) {p q : P.group.E}
    (hp : p ∈ sigmaEigenspace P 1) (hpq : IsRotationPair (α : Weight P) p q) :
    p = P.B p (R.x α) • R.x α + P.B p (R.y α) • R.y α ∧
      q = P.B p (R.x α) • R.y α - P.B p (R.y α) • R.x α := by
  classical
  have hα0 : (α : Weight P) ≠ 0 := positiveRoot_ne_zero P α
  have hpair : ToralCasimir.Pair (bBracket P) (tB P) (α : Weight P) p q := hpq
  have hT : prT P p = 0 := by
    refine prT_normal P _ fun u hu => ?_
    have h := (hpair.orth_torus (toralData P) hα0 u hu).1
    exact (P.symmB _ _).trans h
  have hαpos := ((mem_Phi_iff _).mp α.2).2
  have hother (γ : Φ) (hγ : γ ≠ α) : P.B p (R.x γ) = 0 ∧ P.B p (R.y γ) = 0 := by
    have hγpos := ((mem_Phi_iff _).mp γ.2).2
    have hne : (γ : Weight P) ≠ (α : Weight P) := fun h => hγ (Subtype.ext h)
    have hγp : ToralCasimir.Pair (bBracket P) (tB P) (γ : Weight P) (R.x γ) (R.y γ) := R.rot γ
    obtain ⟨h1, -, h3, -⟩ := hγp.orth_of_ne (toralData P) (chamberPoint P) hγpos hαpos hne hpair
    exact ⟨(P.symmB _ _).trans h1, (P.symmB _ _).trans h3⟩
  have hp' : p = P.B p (R.x α) • R.x α + P.B p (R.y α) • R.y α := by
    conv_lhs => rw [R.expand p hp, hT, zero_add]
    refine Finset.sum_eq_single α (fun γ _ hγ => ?_) (fun h => absurd (Finset.mem_univ α) h)
    rw [(hother γ hγ).1, (hother γ hγ).2, zero_smul, zero_smul, add_zero]
  refine ⟨hp', ?_⟩
  set c := (α : Weight P) (weightSharp P α)
  have hc : c ≠ 0 := (root_sharp_pos α).ne'
  have h1 := (hpq (weightSharp P α)).1
  have h2 := (R.rot α (weightSharp P α)).1
  have h3 := (R.rot α (weightSharp P α)).2
  rw [hp', gb_add_right, gb_smul_right, gb_smul_right, h2, h3] at h1
  apply smul_right_injective _ hc
  simp only
  rw [← h1]
  module

/-! ### The complexification of `𝔨` -/

section Complexification
open TensorProduct Complex

set_option quotPrecheck false in
local notation "𝔨" => ↥(sigmaEigenspace P 1)

variable (P) in
/-- The complexification `𝔨_ℂ = ℂ ⊗_ℝ 𝔨`. -/
abbrev KC := ℂ ⊗[ℝ] ↥(sigmaEigenspace P 1)

/-- The adjoint action of an element of `𝔨` on `𝔨`. -/
def adK (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) : 𝔨 →ₗ[ℝ] 𝔨 :=
  (bracketForm P x).restrict fun k hk => bracket_mem_fixed P x k hx hk

theorem adK_coe (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) (k : 𝔨) :
    ((adK x hx k : 𝔨) : P.group.E) = groupBracket P.group x k := rfl

/-- The complexified adjoint action on `𝔨_ℂ`. -/
def cop (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) : Module.End ℂ (KC P) :=
  (adK x hx).baseChange ℂ

/-- The element `a + i b` of `𝔨_ℂ`. -/
def pr (a b : 𝔨) : KC P := (1 : ℂ) ⊗ₜ a + I • ((1 : ℂ) ⊗ₜ b)

/-- The real part `𝔨_ℂ → 𝔨`. -/
def reK : KC P →ₗ[ℝ] 𝔨 :=
  (TensorProduct.lid ℝ 𝔨).toLinearMap ∘ₗ TensorProduct.map Complex.reLm LinearMap.id

/-- The imaginary part `𝔨_ℂ → 𝔨`. -/
def imK : KC P →ₗ[ℝ] 𝔨 :=
  (TensorProduct.lid ℝ 𝔨).toLinearMap ∘ₗ TensorProduct.map Complex.imLm LinearMap.id

@[simp] theorem reK_tmul (c : ℂ) (k : 𝔨) : reK (c ⊗ₜ k : KC P) = c.re • k := by
  simp [reK]

@[simp] theorem imK_tmul (c : ℂ) (k : 𝔨) : imK (c ⊗ₜ k : KC P) = c.im • k := by
  simp [imK]

theorem pr_eq (a b : 𝔨) : (pr a b : KC P) = (1 : ℂ) ⊗ₜ a + I ⊗ₜ b := by
  rw [pr, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

@[simp] theorem reK_pr (a b : 𝔨) : reK (pr a b : KC P) = a := by
  rw [pr_eq, map_add, reK_tmul, reK_tmul]
  simp

@[simp] theorem imK_pr (a b : 𝔨) : imK (pr a b : KC P) = b := by
  rw [pr_eq, map_add, imK_tmul, imK_tmul]
  simp

theorem pr_surj (m : KC P) : ∃ a b : 𝔨, m = pr a b := by
  induction m using TensorProduct.inductionOn with
  | tmul c k =>
    refine ⟨c.re • k, c.im • k, ?_⟩
    rw [pr_eq, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add m m' hm hm' =>
    obtain ⟨a, b, rfl⟩ := hm
    obtain ⟨a', b', rfl⟩ := hm'
    exact ⟨a + a', b + b', by simp only [pr, TensorProduct.tmul_add, smul_add]; abel⟩

theorem kc_ext {m m' : KC P} (h1 : reK m = reK m') (h2 : imK m = imK m') : m = m' := by
  obtain ⟨a, b, rfl⟩ := pr_surj m
  obtain ⟨a', b', rfl⟩ := pr_surj m'
  simp only [reK_pr, imK_pr] at h1 h2
  rw [h1, h2]

theorem pr_inj {a b a' b' : 𝔨} : (pr a b : KC P) = pr a' b' ↔ a = a' ∧ b = b' :=
  ⟨fun h => ⟨by simpa using congrArg reK h, by simpa using congrArg imK h⟩,
    fun h => by rw [h.1, h.2]⟩

theorem pr_ne_zero {a : 𝔨} (b : 𝔨) (ha : a ≠ 0) : (pr a b : KC P) ≠ 0 := fun h =>
  ha (by simpa using congrArg reK h)

theorem smul_pr (c : ℂ) (a b : 𝔨) :
    c • (pr a b : KC P) = pr (c.re • a - c.im • b) (c.im • a + c.re • b) := by
  refine kc_ext ?_ ?_
  · rw [reK_pr, pr_eq, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_add,
      reK_tmul, reK_tmul]
    simp [sub_eq_add_neg]
  · rw [imK_pr, pr_eq, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_add,
      imK_tmul, imK_tmul]
    simp [add_comm]

theorem pr_add (a b a' b' : 𝔨) : (pr a b : KC P) + pr a' b' = pr (a + a') (b + b') :=
  kc_ext (by simp) (by simp)

theorem pr_sub (a b a' b' : 𝔨) : (pr a b : KC P) - pr a' b' = pr (a - a') (b - b') :=
  kc_ext (by simp) (by simp)

theorem pr_zero : (pr 0 0 : KC P) = 0 := kc_ext (by simp) (by simp)

theorem cop_pr (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1) (a b : 𝔨) :
    cop x hx (pr a b) = pr (adK x hx a) (adK x hx b) := by
  simp [cop, pr, LinearMap.baseChange_tmul]

theorem cop_congr {x x' : P.group.E} (hx : x ∈ sigmaEigenspace P 1)
    (hx' : x' ∈ sigmaEigenspace P 1) (h : x = x') : cop x hx = cop x' hx' := by
  subst h
  rfl

theorem cop_lie (x y : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (hy : y ∈ sigmaEigenspace P 1) :
    cop x hx * cop y hy - cop y hy * cop x hx =
      cop (groupBracket P.group x y) (bracket_mem_fixed P x y hx hy) := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨a, b, rfl⟩ := pr_surj m
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, cop_pr, cop_pr, cop_pr, cop_pr,
    cop_pr, pr_sub, pr_inj]
  constructor <;> refine Subtype.ext ?_ <;>
    simp only [Submodule.coe_sub, adK_coe] <;> rw [gb_leibniz] <;> abel

theorem cop_smul (r : ℝ) (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (hrx : r • x ∈ sigmaEigenspace P 1) : cop (r • x) hrx = (r : ℂ) • cop x hx := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨a, b, rfl⟩ := pr_surj m
  rw [LinearMap.smul_apply, cop_pr, cop_pr, smul_pr, pr_inj]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, zero_add]
  constructor <;> refine Subtype.ext ?_ <;> simp only [Submodule.coe_smul, adK_coe] <;>
    rw [gb_smul_left]

theorem cop_neg (x : P.group.E) (hx : x ∈ sigmaEigenspace P 1)
    (hnx : -x ∈ sigmaEigenspace P 1) : cop (-x) hnx = -cop x hx := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨a, b, rfl⟩ := pr_surj m
  rw [LinearMap.neg_apply, cop_pr, cop_pr, ← neg_one_smul ℂ (pr _ _), smul_pr, pr_inj]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_smul,
    sub_zero, zero_add, neg_one_smul]
  constructor <;> refine Subtype.ext ?_ <;> simp only [Submodule.coe_neg, adK_coe] <;>
    rw [gb_skew, gb_neg_right, gb_skew, neg_neg]

/-- A rotation pair `(a, b)` of speed `β` gives the eigenvector `a - i b` of the complexified
torus action with eigenvalue `i β`. -/
theorem cop_pr_pair {β : Weight P} {a b : 𝔨}
    (h : IsRotationPair β (a : P.group.E) (b : P.group.E)) (u : torusLie P) :
    cop (u : P.group.E) (torusLie_le P u.2) (pr a (-b)) = (I * β u) • (pr a (-b) : KC P) := by
  rw [cop_pr, smul_pr, pr_inj]
  simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, zero_smul,
    mul_im, one_mul, zero_add, smul_neg, sub_neg_eq_add]
  constructor <;> refine Subtype.ext ?_ <;>
    simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul, adK_coe, map_neg]
  · rw [(h u).1]
  · rw [(h u).2]
    simp

/-! ### The `sl₂`-triple of a positive root -/

section Triple
variable (R : RootFrame P) (α : Φ)

theorem sharp_mem (μ : Weight P) : (weightSharp P μ : P.group.E) ∈ sigmaEigenspace P 1 :=
  torusLie_le P (weightSharp P μ).2

/-- `ad (x_α)` on `𝔨_ℂ`. -/
def opX (α : Φ) : Module.End ℂ (KC P) := cop (R.x α) (R.x_mem α)
/-- `ad (y_α)` on `𝔨_ℂ`. -/
def opY (α : Φ) : Module.End ℂ (KC P) := cop (R.y α) (R.y_mem α)
/-- `ad (u)` on `𝔨_ℂ` for `u ∈ Lie(T_K)`. -/
def opT (u : torusLie P) : Module.End ℂ (KC P) := cop (u : P.group.E) (torusLie_le P u.2)

/-- `α(α^♯)` as a complex number. -/
def cR (α : Φ) : ℂ := (((α : Weight P) (weightSharp P α) : ℝ) : ℂ)

theorem cR_ne_zero (α : Φ) : cR α ≠ 0 := Complex.ofReal_ne_zero.mpr (root_sharp_pos α).ne'

/-- The normalised coroot direction `ad (α^♯ / α(α^♯))`. -/
def opN (α : Φ) : Module.End ℂ (KC P) := (cR α)⁻¹ • opT (weightSharp P α)
/-- The raising operator `(1/c) ad (x_α - i y_α)`. -/
def eOp (α : Φ) : Module.End ℂ (KC P) := (cR α)⁻¹ • (opX R α - I • opY R α)
/-- The lowering operator `-ad (x_α + i y_α)`. -/
def fOp (α : Φ) : Module.End ℂ (KC P) := (-1 : ℂ) • (opX R α + I • opY R α)
/-- The coroot operator `-2i ad (α^♯ / α(α^♯))`. -/
def hOpK (α : Φ) : Module.End ℂ (KC P) := (-2 * I) • opN α

theorem opXY (α : Φ) : opX R α * opY R α - opY R α * opX R α = opT (weightSharp P α) :=
  (cop_lie _ _ _ _).trans (cop_congr _ _ (R.bracket_x_y_eq α))

theorem opTX (α : Φ) (u : torusLie P) :
    opT u * opX R α - opX R α * opT u = (((α : Weight P) u : ℝ) : ℂ) • opY R α := by
  refine (cop_lie _ _ _ _).trans ?_
  rw [cop_congr _ ((sigmaEigenspace P 1).smul_mem _ (R.y_mem α)) (R.rot α u).1,
    cop_smul _ _ (R.y_mem α)]
  rfl

theorem opTY (α : Φ) (u : torusLie P) :
    opT u * opY R α - opY R α * opT u = (-(((α : Weight P) u : ℝ) : ℂ)) • opX R α := by
  refine (cop_lie _ _ _ _).trans ?_
  rw [cop_congr _ ((sigmaEigenspace P 1).smul_mem _ (R.x_mem α)) (R.rot α u).2,
    cop_smul _ _ (R.x_mem α)]
  push_cast
  rfl

theorem opNX (α : Φ) : opN α * opX R α - opX R α * opN α = opY R α := by
  rw [opN, smul_mul_assoc, mul_smul_comm]
  have h := opTX R α (weightSharp P α)
  have hc : (cR α)⁻¹ * cR α = 1 := inv_mul_cancel₀ (cR_ne_zero α)
  change _ = (cR α : ℂ) • _ at h
  linear_combination (norm := module) (cR α)⁻¹ • h + hc • opY R α

theorem opNY (α : Φ) : opN α * opY R α - opY R α * opN α = -opX R α := by
  rw [opN, smul_mul_assoc, mul_smul_comm]
  have h := opTY R α (weightSharp P α)
  have hc : (cR α)⁻¹ * cR α = 1 := inv_mul_cancel₀ (cR_ne_zero α)
  change _ = (-cR α : ℂ) • _ at h
  linear_combination (norm := module) (cR α)⁻¹ • h - hc • opX R α

theorem hOpK_pr_pair (α : Φ) {β : Weight P} {a b : 𝔨}
    (h : IsRotationPair β (a : P.group.E) (b : P.group.E)) :
    hOpK α (pr a (-b)) = ((2 * β (weightSharp P α) / (α : Weight P) (weightSharp P α) : ℝ) : ℂ) •
      (pr a (-b) : KC P) := by
  rw [hOpK, opN, LinearMap.smul_apply, LinearMap.smul_apply, opT, cop_pr_pair h, smul_smul,
    smul_smul]
  congr 1
  have hc := cR_ne_zero α
  simp only [cR] at hc ⊢
  push_cast
  field_simp
  linear_combination (-(β (weightSharp P α) : ℂ)) * Complex.I_sq

theorem x_ne_zero (α : Φ) : R.x α ≠ 0 := fun h => by
  have := R.xx_self α
  rw [h] at this
  have h0 : P.B (0 : P.group.E) (0 : P.group.E) = 0 := LinearMap.map_zero₂ P.B 0
  rw [h0] at this
  exact zero_ne_one this

theorem isSl2 (α : Φ) : IsSl2Triple (hOpK α) (eOp R α) (fOp R α) where
  h_ne_zero := by
    intro h0
    have h := hOpK_pr_pair α (a := ⟨R.x α, R.x_mem α⟩) (b := ⟨R.y α, R.y_mem α⟩) (R.rot α)
    rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h
    refine h.elim (fun h => ?_) (pr_ne_zero _ fun h => x_ne_zero R α (congrArg Subtype.val h))
    rw [Complex.ofReal_eq_zero, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith [root_sharp_pos α]
    · exact (root_sharp_pos α).ne' h
  lie_e_f := by
    rw [LieRing.of_associative_ring_bracket, eOp, fOp, hOpK, opN]
    have h := opXY R α
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_add, smul_smul, mul_neg, neg_mul]
    linear_combination (norm := module) (-2 * I * (cR α)⁻¹) • h
  lie_h_e_nsmul := by
    rw [LieRing.of_associative_ring_bracket, eOp, hOpK, two_nsmul, ← two_smul ℂ]
    have h2 := opNX R α
    have h3 := opNY R α
    have hI : I * I = -1 := Complex.I_mul_I
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_neg,
      neg_mul]
    linear_combination (norm := module) (-2 * I * (cR α)⁻¹) • h2 -
      (-2 * I * (cR α)⁻¹ * I) • h3 + hI • ((-2 * (cR α)⁻¹) • opX R α)
  lie_h_f_nsmul := by
    rw [LieRing.of_associative_ring_bracket, fOp, hOpK, two_nsmul, ← two_smul ℂ]
    have h2 := opNX R α
    have h3 := opNY R α
    have hI : I * I = -1 := Complex.I_mul_I
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_neg,
      neg_mul]
    linear_combination (norm := module) (2 * I) • h2 + (2 * I * I) • h3 + hI • ((-2 : ℂ) • opX R α)

end Triple

/-! ### Integrality and reducedness -/

/-- **Integrality.** For a positive root `α` and any root `β` of `K`, `2 β(α^♯)/α(α^♯) ∈ ℤ`. -/
theorem rootK_int_pos (α : Φ) {β : Weight P} (hβ : β ∈ Rts) :
    ∃ k : ℤ, 2 * β (weightSharp P α) / (α : Weight P) (weightSharp P α) = k := by
  obtain ⟨R⟩ := exists_rootFrame P
  obtain ⟨-, x, hx, y, hy, hx0, hxy⟩ := hβ
  have hz : (pr (⟨x, hx⟩ : 𝔨) (-⟨y, hy⟩) : KC P) ≠ 0 :=
    pr_ne_zero _ fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := Sl2Gen.eigenvalue_int (isSl2 R α) hz
    (hOpK_pr_pair α (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy)
  exact ⟨k, by exact_mod_cast hk⟩


/-- **No doubled roots.** If `α` is a positive root of `K`, then `2α` is not a root. -/
theorem two_smul_not_root_pos (α : Φ) : (2 : ℝ) • (α : Weight P) ∉ Rts := by
  intro h2
  obtain ⟨R⟩ := exists_rootFrame P
  obtain ⟨-, x, hx, y, hy, hx0, hxy⟩ := h2
  have hz : (pr (⟨x, hx⟩ : 𝔨) (-⟨y, hy⟩) : KC P) ≠ 0 :=
    pr_ne_zero _ fun h => hx0 (congrArg Subtype.val h)
  have hI : I * I = -1 := Complex.I_mul_I
  refine Sl2Gen.no_double_weight (isSl2 R α) (fun u : torusLie P => opT u)
    (fun u => I * (((α : Weight P) u : ℝ) : ℂ)) (fun u => ?_) (fun u => ?_) (fun m hm => ?_) hz
    (fun u => ?_) ?_
  · have h2 := opTX R α u
    have h3 := opTY R α u
    rw [eOp, mul_smul_comm, smul_mul_assoc]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    linear_combination (norm := module) (cR α)⁻¹ • h2 - ((cR α)⁻¹ * I) • h3 +
      hI • (((cR α)⁻¹ * (((α : Weight P) u : ℝ) : ℂ)) • opY R α)
  · have h2 := opTX R α u
    have h3 := opTY R α u
    rw [fOp, mul_smul_comm, smul_mul_assoc]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    linear_combination (norm := module) (-1 : ℂ) • h2 - I • h3 -
      hI • ((((α : Weight P) u : ℝ) : ℂ) • opY R α)
  · obtain ⟨a, b, rfl⟩ := pr_surj m
    have hrot : IsRotationPair (α : Weight P) (b : P.group.E) (a : P.group.E) := fun u => by
      have h := hm u
      rw [opT, cop_pr, smul_pr, pr_inj] at h
      simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        zero_smul, mul_im, one_mul, zero_add, zero_sub, add_zero] at h
      refine ⟨?_, ?_⟩
      · have := congrArg Subtype.val h.2
        simpa [adK_coe] using this
      · have := congrArg Subtype.val h.1
        simp only [adK_coe, Submodule.coe_neg, Submodule.coe_smul] at this
        rw [this, neg_smul]
    obtain ⟨hb, ha⟩ := R.pair_eq α b.2 hrot
    generalize P.B (b : P.group.E) (R.x α) = s at hb ha
    generalize P.B (b : P.group.E) (R.y α) = t at hb ha
    have hxy' := R.bracket_x_y_eq α
    have hyx : groupBracket P.group (R.y α) (R.x α) = -(weightSharp P α : P.group.E) := by
      rw [gb_skew, hxy']
    have e1 : groupBracket P.group (R.x α) a = -groupBracket P.group (R.y α) b := by
      rw [ha, hb, gb_sub_right, gb_add_right, gb_smul_right, gb_smul_right, gb_smul_right,
        gb_smul_right, gb_self, gb_self, hxy', hyx]
      module
    have e2 : groupBracket P.group (R.x α) b = groupBracket P.group (R.y α) a := by
      rw [ha, hb, gb_sub_right, gb_add_right, gb_smul_right, gb_smul_right, gb_smul_right,
        gb_smul_right, gb_self, gb_self, hxy', hyx]
      module
    rw [eOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, opX, opY, cop_pr,
      cop_pr, smul_pr, pr_sub]
    simp only [I_re, I_im, zero_smul, one_smul, zero_sub, add_zero]
    have hzero : (pr (adK (R.x α) (R.x_mem α) a - -adK (R.y α) (R.y_mem α) b)
        (adK (R.x α) (R.x_mem α) b - adK (R.y α) (R.y_mem α) a) : KC P) = 0 := by
      rw [← pr_zero, pr_inj]
      constructor <;> refine Subtype.ext ?_
      · simp only [Submodule.coe_add, adK_coe, e1, sub_neg_eq_add, neg_add_cancel,
          ZeroMemClass.coe_zero]
      · simp only [Submodule.coe_sub, adK_coe, e2, sub_self, ZeroMemClass.coe_zero]
    rw [hzero, smul_zero]
  · change cop _ _ _ = _
    rw [cop_pr_pair hxy u]
    congr 1
    rw [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  · rw [hOpK_pr_pair α hxy]
    congr 1
    have hc : (((α : Weight P) (weightSharp P α) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (root_sharp_pos α).ne'
    rw [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    norm_num

end Complexification

/-! ### All roots -/

theorem rootK_pos_or_neg {β : Weight P} (hβ : β ∈ Rts) : β ∈ Φ ∨ -β ∈ Φ := by
  rcases lt_or_gt_of_ne (rootsK_regular hβ) with h | h
  · exact Or.inr ((mem_Phi_iff _).mpr ⟨rootsK_neg hβ, by
      rw [LinearMap.neg_apply]; linarith⟩)
  · exact Or.inl ((mem_Phi_iff _).mpr ⟨hβ, h⟩)

theorem sharp_self_pos {α : Weight P} (hα : α ≠ 0) : 0 < α (weightSharp P α) := by
  have hne : weightSharp P α ≠ 0 := (weightSharp P).map_ne_zero_iff.mpr hα
  rw [← weightSharp_spec P α (weightSharp P α)]
  exact P.posB _ fun h0 => hne (Subtype.ext h0)

/-- **Integrality** of the roots of `K`: `2 β(α^♯)/α(α^♯) ∈ ℤ` for all roots `α, β`. -/
theorem rootK_int {α β : Weight P} (hα : α ∈ Rts) (hβ : β ∈ Rts) :
    ∃ k : ℤ, 2 * β (weightSharp P α) / α (weightSharp P α) = k := by
  rcases rootK_pos_or_neg hα with h | h
  · exact rootK_int_pos ⟨α, h⟩ hβ
  · obtain ⟨k, hk⟩ := rootK_int_pos ⟨-α, h⟩ hβ
    refine ⟨-k, ?_⟩
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at hk
    push_cast
    rw [← hk]
    ring

/-- **No doubled roots** of `K`. -/
theorem two_smul_not_rootK {α : Weight P} (hα : α ∈ Rts) : (2 : ℝ) • α ∉ Rts := by
  rcases rootK_pos_or_neg hα with h | h
  · exact two_smul_not_root_pos ⟨α, h⟩
  · intro h2
    refine two_smul_not_root_pos ⟨-α, h⟩ ?_
    rw [smul_neg]
    exact rootsK_neg h2

/-- **Reducedness** of the roots of `K`: the only roots proportional to a root `α` are `±α`. -/
theorem rootK_reduced {α β : Weight P} (hα : α ∈ Rts) (hβ : β ∈ Rts) {r : ℝ}
    (h : β = r • α) : r = 1 ∨ r = -1 := by
  have hα0 : α ≠ 0 := hα.1
  have hr : r ≠ 0 := by
    rintro rfl
    exact hβ.1 (by rw [h, zero_smul])
  have hc := sharp_self_pos hα0
  obtain ⟨k1, hk1⟩ := rootK_int hα hβ
  obtain ⟨k2, hk2⟩ := rootK_int hβ hα
  have e1 : (k1 : ℝ) = 2 * r := by
    rw [← hk1, h, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  have e2 : (k2 : ℝ) * r = 2 := by
    rw [← hk2, h, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    rw [map_smul, smul_eq_mul]
  have hk : k1 * k2 = 4 := by
    have : (k1 : ℝ) * k2 = 4 := by rw [e1]; linear_combination 2 * e2
    exact_mod_cast this
  have hdvd : k1.natAbs ≤ 4 := Nat.le_of_dvd (by norm_num)
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro k2 hk) |>.trans (by norm_num))
  have hr' : r = k1 / 2 := by rw [e1]; ring
  have hle : -4 ≤ k1 ∧ k1 ≤ 4 := by omega
  obtain ⟨hl, hu⟩ := hle
  have n2 : r ≠ 2 := fun hr2 => two_smul_not_rootK hα (by rw [← hr2, ← h]; exact hβ)
  have n2' : r ≠ -2 := fun hr2 => two_smul_not_rootK (rootsK_neg hα)
    (by convert hβ using 1; rw [h, hr2]; module)
  have n12 : r ≠ 1 / 2 := fun hr2 => two_smul_not_rootK hβ
    (by convert hα using 1; rw [h, hr2]; module)
  have n12' : r ≠ -1 / 2 := fun hr2 => two_smul_not_rootK (rootsK_neg hβ)
    (by convert hα using 1; rw [h, hr2]; module)
  have hcases : k1 = 4 ∨ k1 = -4 ∨ k1 = 2 ∨ k1 = -2 ∨ k1 = 1 ∨ k1 = -1 := by
    interval_cases k1 <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hr'
  · exact (n2 hr').elim
  · exact (n2' hr').elim
  · exact Or.inl hr'
  · exact Or.inr hr'
  · exact (n12 (by rw [hr'])).elim
  · exact (n12' (by rw [hr']; norm_num)).elim


/-- The only positive root proportional to a positive root `α` is `α` itself. -/
theorem positiveRootK_reduced (α : Φ) :
    ∀ β ∈ Φ, (∃ r : ℝ, β = r • (α : Weight P)) → β = α := by
  rintro β hβ ⟨r, rfl⟩
  have hα := (mem_Phi_iff _).mp α.2
  have hβ' := (mem_Phi_iff _).mp hβ
  rcases rootK_reduced hα.1 hβ'.1 rfl with rfl | rfl
  · rw [one_smul]
  · have := hβ'.2
    rw [LinearMap.smul_apply, smul_eq_mul] at this
    linarith [hα.2]

/-- **Anti-invariance of the Weyl denominator** under every reflection `s_α`, `α` a positive root
of `K` (in particular under the simple reflections). -/
theorem comapDual_rootReflection_weylElt' (α : Φ) :
    comapDual (rootReflection α).toLinearMap (weylElt P) = -weylElt P :=
  comapDual_rootReflection_weylElt α (positiveRootK_reduced α)

/-! ### The root pairing of `K` -/

section Pairing

theorem sharp_symm (α β : Weight P) : α (weightSharp P β) = β (weightSharp P α) := by
  rw [← weightSharp_spec P α, ← weightSharp_spec P β]
  exact P.symmB _ _

/-- The coroot `α^∨ = (2/α(α^♯)) α^♯`. -/
def corootK (α : Weight P) : torusLie P := (2 / α (weightSharp P α)) • weightSharp P α

theorem apply_corootK (α β : Weight P) :
    β (corootK α) = 2 * β (weightSharp P α) / α (weightSharp P α) := by
  rw [corootK, map_smul, smul_eq_mul]
  ring

theorem self_corootK {α : Weight P} (hα : α ≠ 0) : α (corootK α) = 2 := by
  rw [apply_corootK]
  field_simp [(sharp_self_pos hα).ne']

theorem corootK_neg (α : Weight P) : corootK (-α) = -corootK α := by
  rw [corootK, corootK, map_neg, map_neg, LinearMap.neg_apply, neg_neg, smul_neg]

theorem corootK_injOn {α β : Weight P} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : corootK α = corootK β) : α = β := by
  have ha := sharp_self_pos hα
  have hb := sharp_self_pos hβ
  have e1 : α (corootK β) = 2 := by rw [← h, self_corootK hα]
  have e2 : β (corootK α) = 2 := by rw [h, self_corootK hβ]
  rw [apply_corootK] at e1 e2
  rw [sharp_symm] at e1
  have hab : α (weightSharp P α) = β (weightSharp P β) := by
    field_simp at e1 e2
    linarith
  apply (weightSharp P).injective
  have h' := congrArg (fun v => (α (weightSharp P α) / 2) • v) h
  simp only [corootK, smul_smul] at h'
  rw [← hab] at h'
  field_simp at h'
  simpa using h'

/-- The reflected root `β - β(α^∨) α`. -/
theorem sub_corootK_eq_comp {α : Φ} (β : Weight P) :
    β - β (corootK α) • (α : Weight P) = β ∘ₗ (rootReflection α).toLinearMap := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    rootReflection_apply, map_sub, map_smul, apply_corootK, smul_eq_mul, smul_eq_mul]
  ring

theorem refl_mem_rootsK {α β : Weight P} (hα : α ∈ Rts) (hβ : β ∈ Rts) :
    β - β (corootK α) • α ∈ Rts := by
  have key (γ : Φ) : β - β (corootK γ) • (γ : Weight P) ∈ Rts := by
    obtain ⟨n, hn, hw⟩ := exists_rootReflection γ
    rw [sub_corootK_eq_comp]
    exact rootsK_comp n hn _ hw hβ
  rcases rootK_pos_or_neg hα with h | h
  · exact key ⟨α, h⟩
  · have := key ⟨-α, h⟩
    simp only [corootK_neg, map_neg, smul_neg, neg_smul, neg_neg] at this
    exact this

theorem corootK_refl {α β : Weight P} (hα : α ≠ 0) (hβ : β ≠ 0) :
    corootK β - α (corootK β) • corootK α = corootK (β - β (corootK α) • α) := by
  have ha := (sharp_self_pos hα).ne'
  have hb := (sharp_self_pos hβ).ne'
  set m := β (weightSharp P α)
  have hm : α (weightSharp P β) = m := sharp_symm α β
  have hγ : (β - β (corootK α) • α) (weightSharp P (β - β (corootK α) • α)) =
      β (weightSharp P β) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      apply_corootK, hm]
    field_simp
    ring
  conv_rhs => rw [corootK, hγ]
  rw [corootK, corootK, map_smul, smul_eq_mul, hm]
  simp only [map_sub, map_smul]
  rw [smul_eq_mul]
  module

variable (P) in
/-- The index type of the roots of `K`. -/
abbrev RootIdx := ↥(adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1))

instance : Finite (RootIdx P) := (adjointRoots_finite _ _ _).to_subtype

/-- The roots of `K`. -/
def rootEmb : RootIdx P ↪ Module.Dual ℝ (torusLie P) := Function.Embedding.subtype _

/-- The coroots of `K`. -/
def corootEmb : RootIdx P ↪ torusLie P :=
  ⟨fun β => corootK (β : Weight P), fun a b h => Subtype.ext (corootK_injOn a.2.1 b.2.1 h)⟩

variable (P) in
/-- **The root pairing of `K`** on `(Lie(T_K))^* × Lie(T_K)`, with coroots
`α^∨ = (2/α(α^♯)) α^♯`. -/
def rootPairingK : RootPairing (RootIdx P) ℝ (Module.Dual ℝ (torusLie P)) (torusLie P) :=
  RootPairing.mk' (LinearMap.id : Module.Dual ℝ (torusLie P) →ₗ[ℝ] Module.Dual ℝ (torusLie P))
    rootEmb corootEmb (fun i => self_corootK i.2.1)
    (by
      rintro i - ⟨j, rfl⟩
      exact ⟨⟨_, refl_mem_rootsK i.2 j.2⟩, by
        simp [rootEmb, corootEmb, Module.preReflection_apply]
        rfl⟩)
    (by
      rintro i - ⟨j, rfl⟩
      refine ⟨⟨_, refl_mem_rootsK i.2 j.2⟩, ?_⟩
      simp only [corootEmb, rootEmb, Function.Embedding.subtype_apply, Module.preReflection_apply]
      exact (corootK_refl i.2.1 j.2.1).symm)

@[simp] theorem rootPairingK_root (i : RootIdx P) : (rootPairingK P).root i = i := rfl

@[simp] theorem rootPairingK_coroot (i : RootIdx P) :
    (rootPairingK P).coroot i = corootK (i : Weight P) := rfl

theorem rootPairingK_pairing (i j : RootIdx P) :
    (rootPairingK P).pairing i j = (i : Weight P) (corootK (j : Weight P)) := rfl

instance : (rootPairingK P).IsCrystallographic where
  exists_value i j := by
    obtain ⟨k, hk⟩ := rootK_int j.2 i.2
    exact ⟨k, by rw [rootPairingK_pairing, apply_corootK, hk]; rfl⟩

instance : (rootPairingK P).IsReduced where
  eq_or_eq_neg i j h := by
    rw [LinearIndependent.pair_iff] at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    simp only [rootPairingK_root] at hab ⊢
    have hi := i.2.1
    have hj := j.2.1
    have ha : a ≠ 0 := by
      rintro rfl
      have hb : b ≠ 0 := hne rfl
      rw [zero_smul, zero_add] at hab
      exact hj ((smul_eq_zero.mp hab).resolve_left hb)
    have hi' : (i : Weight P) = (-b / a) • (j : Weight P) := by
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hab,
        smul_smul, inv_mul_cancel₀ ha, one_smul]
    rcases rootK_reduced j.2 i.2 hi' with h | h <;> rw [hi', h]
    · left; rw [one_smul]
    · right; ext u; simp

/-! ### A base whose positive roots are the positive roots of `K` -/

variable (P) in
/-- Evaluation at the chamber point. -/
def chamberDual : Module.Dual ℝ (Module.Dual ℝ (torusLie P)) :=
  Module.Dual.eval ℝ (torusLie P) (chamberPoint P)

theorem chamberDual_root (i : RootIdx P) :
    chamberDual P ((rootPairingK P).root i) = (i : Weight P) (chamberPoint P) := rfl

theorem chamberDual_root_ne (i : RootIdx P) : chamberDual P ((rootPairingK P).root i) ≠ 0 :=
  rootsK_regular i.2

variable (P) in
/-- The simple roots: positive roots which are not sums of two positive roots. -/
def simpleIdx : Set (RootIdx P) :=
  IsAddIndecomposable.baseOf (rootPairingK P).root (chamberDual P : Module.Dual ℝ _ →+ ℝ)

theorem simpleIdx_linearIndepOn : LinearIndepOn ℝ (rootPairingK P).root (simpleIdx P) :=
  (rootPairingK P).linearIndepOn_root_baseOf' (S := ℝ) (chamberDual P) chamberDual_root_ne

theorem simpleIdx_closure (i : RootIdx P) :
    (rootPairingK P).root i ∈ AddSubmonoid.closure ((rootPairingK P).root '' simpleIdx P) ∨
      -(rootPairingK P).root i ∈ AddSubmonoid.closure ((rootPairingK P).root '' simpleIdx P) := by
  let := (rootPairingK P).indexNeg
  exact IsAddIndecomposable.mem_or_neg_mem_closure_baseOf _ _ i (chamberDual_root_ne i)
    (by simp [-rootPairingK_root])

theorem simpleIdx_pos {i : RootIdx P} (hi : i ∈ simpleIdx P) :
    0 < (i : Weight P) (chamberPoint P) :=
  IsAddIndecomposable.baseOf_subset_pos _ _ hi

section Restrict

noncomputable local instance fintypeRootIdx : Fintype (RootIdx P) := Fintype.ofFinite _

variable (P) in
/-- The root system on the spans of the roots and coroots of `K`. -/
abbrev rootSystemK := (rootPairingK P).restrictScalars' ℝ

instance : (rootSystemK P).IsCrystallographic where
  exists_value i j := by
    obtain ⟨z, hz⟩ := (rootPairingK P).exists_value (S := ℤ) i j
    refine ⟨z, ?_⟩
    have h := (rootPairingK P).restrictScalars_pairing ℝ i j
    rw [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [hz, h]

instance : (rootSystemK P).IsReduced where
  eq_or_eq_neg i j h := by
    have h' : ¬ LinearIndependent ℝ ![(rootPairingK P).root i, (rootPairingK P).root j] := by
      intro hli
      refine h (LinearIndependent.of_comp (Submodule.span ℝ (Set.range (rootPairingK P).root)).subtype ?_)
      convert hli using 1
      ext k
      fin_cases k <;> rfl
    rcases RootPairing.IsReduced.eq_or_eq_neg i j h' with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)

theorem closure_sub_to {W0 : Type*} [AddCommGroup W0] [Module ℝ W0] (V : Submodule ℝ W0)
    (r : RootIdx P → V) (t : Set (RootIdx P)) (x : V)
    (hx : (x : W0) ∈ AddSubmonoid.closure ((fun i => (r i : W0)) '' t)) :
    x ∈ AddSubmonoid.closure (r '' t) := by
  have hle : AddSubmonoid.closure ((fun i => (r i : W0)) '' t) ≤
      (AddSubmonoid.closure (r '' t)).map V.subtype.toAddMonoidHom := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨r i, AddSubmonoid.subset_closure ⟨i, hi, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  rwa [show y = x from Subtype.ext hyx] at hy

theorem closure_sub_from {W0 : Type*} [AddCommGroup W0] [Module ℝ W0] (V : Submodule ℝ W0)
    (r : RootIdx P → V) (t : Set (RootIdx P)) (x : V)
    (hx : x ∈ AddSubmonoid.closure (r '' t)) :
    (x : W0) ∈ AddSubmonoid.closure ((fun i => (r i : W0)) '' t) := by
  have := AddSubmonoid.mem_map_of_mem V.subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_mclosure, Set.image_image] at this
  exact this

theorem linIndep_sub_to {W0 : Type*} [AddCommGroup W0] [Module ℝ W0] (V : Submodule ℝ W0)
    (r : RootIdx P → V) (t : Set (RootIdx P))
    (h : LinearIndepOn ℝ (fun i => (r i : W0)) t) : LinearIndepOn ℝ r t :=
  LinearIndependent.of_comp V.subtype h

theorem linIndep_sub_from {W0 : Type*} [AddCommGroup W0] [Module ℝ W0] (V : Submodule ℝ W0)
    (r : RootIdx P → V) (t : Set (RootIdx P))
    (h : LinearIndepOn ℝ r t) : LinearIndepOn ℝ (fun i => (r i : W0)) t :=
  h.map' V.subtype (Submodule.ker_subtype V)

theorem rootSystemK_root (i : RootIdx P) :
    ((rootSystemK P).root i : Module.Dual ℝ (torusLie P)) = (rootPairingK P).root i :=
  (rootPairingK P).restrictScalars_coe_root ℝ i

theorem rootSystemK_coroot (i : RootIdx P) :
    ((rootSystemK P).coroot i : torusLie P) = (rootPairingK P).coroot i :=
  (rootPairingK P).restrictScalars_coe_coroot ℝ i

theorem root_eq_coe :
    (rootPairingK P).root = fun i => ((rootSystemK P).root i : Module.Dual ℝ (torusLie P)) :=
  funext fun i => (rootSystemK_root i).symm

theorem coroot_eq_coe :
    (rootPairingK P).coroot = fun i => ((rootSystemK P).coroot i : torusLie P) :=
  funext fun i => (rootSystemK_coroot i).symm

theorem rootSystemK_closure (i : RootIdx P) :
    (rootSystemK P).root i ∈ AddSubmonoid.closure ((rootSystemK P).root '' simpleIdx P) ∨
      -(rootSystemK P).root i ∈ AddSubmonoid.closure ((rootSystemK P).root '' simpleIdx P) := by
  have h := simpleIdx_closure i
  rw [root_eq_coe] at h
  rcases h with h | h
  · exact Or.inl (closure_sub_to _ _ _ _ h)
  · exact Or.inr (closure_sub_to _ _ _ _ h)

theorem rootSystemK_linearIndepOn : LinearIndepOn ℝ (rootSystemK P).root (simpleIdx P) := by
  have h := simpleIdx_linearIndepOn (P := P)
  rw [root_eq_coe] at h
  exact linIndep_sub_to _ _ _ h

set_option maxHeartbeats 1000000 in
variable (P) in
/-- The base of the root system on the spans. -/
def baseQ : (rootSystemK P).Base :=
  RootPairing.Base.mk' (rootSystemK P) (simpleIdx P) rootSystemK_linearIndepOn rootSystemK_closure

theorem mem_baseQ_support (i : RootIdx P) : i ∈ (baseQ P).support ↔ i ∈ simpleIdx P := by
  simp [baseQ, RootPairing.Base.mk']

end Restrict

theorem li_root_of (t : Set (RootIdx P)) (h : LinearIndepOn ℝ (rootSystemK P).root t) :
    LinearIndepOn ℝ (rootPairingK P).root t := by
  rw [root_eq_coe]
  exact linIndep_sub_from _ _ _ h

theorem li_coroot_of (t : Set (RootIdx P)) (h : LinearIndepOn ℝ (rootSystemK P).coroot t) :
    LinearIndepOn ℝ (rootPairingK P).coroot t := by
  rw [coroot_eq_coe]
  exact linIndep_sub_from _ _ _ h

theorem root_mem_of (t : Set (RootIdx P)) (i : RootIdx P)
    (h : (rootSystemK P).root i ∈ AddSubmonoid.closure ((rootSystemK P).root '' t) ∨
      -(rootSystemK P).root i ∈ AddSubmonoid.closure ((rootSystemK P).root '' t)) :
    (rootPairingK P).root i ∈ AddSubmonoid.closure ((rootPairingK P).root '' t) ∨
      -(rootPairingK P).root i ∈ AddSubmonoid.closure ((rootPairingK P).root '' t) := by
  rw [root_eq_coe]
  rcases h with h | h
  · exact Or.inl (closure_sub_from _ _ _ _ h)
  · exact Or.inr (closure_sub_from _ _ _ _ h)

theorem coroot_mem_of (t : Set (RootIdx P)) (i : RootIdx P)
    (h : (rootSystemK P).coroot i ∈ AddSubmonoid.closure ((rootSystemK P).coroot '' t) ∨
      -(rootSystemK P).coroot i ∈ AddSubmonoid.closure ((rootSystemK P).coroot '' t)) :
    (rootPairingK P).coroot i ∈ AddSubmonoid.closure ((rootPairingK P).coroot '' t) ∨
      -(rootPairingK P).coroot i ∈ AddSubmonoid.closure ((rootPairingK P).coroot '' t) := by
  rw [coroot_eq_coe]
  rcases h with h | h
  · exact Or.inl (closure_sub_from _ _ _ _ h)
  · exact Or.inr (closure_sub_from _ _ _ _ h)

variable (P) in
/-- **A base of the root pairing of `K`**: the simple roots for the chamber point. -/
def baseK : (rootPairingK P).Base where
  support := (baseQ P).support
  linearIndepOn_root := li_root_of _ (baseQ P).linearIndepOn_root
  linearIndepOn_coroot := li_coroot_of _ (baseQ P).linearIndepOn_coroot
  root_mem_or_neg_mem i := root_mem_of _ i ((baseQ P).root_mem_or_neg_mem i)
  coroot_mem_or_neg_mem i := coroot_mem_of _ i ((baseQ P).coroot_mem_or_neg_mem i)

theorem mem_baseK_support (i : RootIdx P) : i ∈ (baseK P).support ↔ i ∈ simpleIdx P :=
  mem_baseQ_support i

/-- **The positive roots of the base `baseK` are exactly the positive roots of `K`.** -/
theorem baseK_isPos_iff (i : RootIdx P) :
    (baseK P).IsPos i ↔ (i : Weight P) ∈ positiveRootsK P := by
  classical
  obtain ⟨c, hcs, hc, heq⟩ := (baseK P).exists_root_eq_sum_int i
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.height_eq_sum heq]
  have hmem : (i : Weight P) ∈ positiveRootsK P ↔ 0 < (i : Weight P) (chamberPoint P) :=
    ⟨fun h => h.2, fun h => ⟨i.2, h⟩⟩
  rw [hmem]
  have hf : (i : Weight P) (chamberPoint P) =
      ∑ j ∈ (baseK P).support, (c j : ℝ) * (j : Weight P) (chamberPoint P) := by
    have := congrArg (chamberDual P) heq
    rw [map_sum] at this
    simp only [map_zsmul, chamberDual_root, zsmul_eq_mul] at this
    exact this
  have hw (j : RootIdx P) (hj : j ∈ (baseK P).support) : 0 < (j : Weight P) (chamberPoint P) :=
    simpleIdx_pos ((mem_baseK_support j).mp hj)
  have hsupp (j : RootIdx P) (hj : c j ≠ 0) : j ∈ (baseK P).support := hcs hj
  rw [hf]
  rcases hc with hc | hc
  · obtain ⟨hc0, j, hj⟩ := Pi.lt_def.mp hc
    have hj' : j ∈ (baseK P).support := hsupp j (ne_of_gt hj)
    have h1 : 0 < ∑ j ∈ (baseK P).support, c j :=
      Finset.sum_pos' (fun k _ => hc0 k) ⟨j, hj', hj⟩
    have h2 : 0 < ∑ j ∈ (baseK P).support, (c j : ℝ) * (j : Weight P) (chamberPoint P) :=
      Finset.sum_pos' (fun k hk => mul_nonneg (by exact_mod_cast hc0 k) (hw k hk).le)
        ⟨j, hj', mul_pos (by exact_mod_cast hj) (hw j hj')⟩
    exact ⟨fun _ => h2, fun _ => h1⟩
  · obtain ⟨hc0, j, hj⟩ := Pi.lt_def.mp hc
    have hj' : j ∈ (baseK P).support := hsupp j (ne_of_lt hj)
    have h1 : ∑ j ∈ (baseK P).support, c j < 0 :=
      Finset.sum_neg' (fun k _ => hc0 k) ⟨j, hj', hj⟩
    have h2 : ∑ j ∈ (baseK P).support, (c j : ℝ) * (j : Weight P) (chamberPoint P) < 0 :=
      Finset.sum_neg' (fun k hk => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc0 k)
        (hw k hk).le) ⟨j, hj', mul_neg_of_neg_of_pos (by exact_mod_cast hj) (hw j hj')⟩
    exact ⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd h (not_lt.mpr h2.le)⟩

/-- The reflection `s_α` of `Lie(T_K)` is the coreflection of the root pairing. -/
theorem rootReflection_eq_coreflection (α : Φ) :
    rootReflection α = (rootPairingK P).coreflection ⟨α, ((mem_Phi_iff _).mp α.2).1⟩ := by
  refine LinearEquiv.ext fun u => ?_
  rw [rootReflection_apply, RootPairing.coreflection_apply, rootPairingK_coroot, corootK, smul_smul]
  congr 2
  change _ = (α : Weight P) u * _
  ring

end Pairing


end CartanDetection

module
public import CartanDetection.Lib.ReductiveModules
public import CartanDetection.Lib.WeylNumerators
public import CartanDetection.Lib.RealToralRoots

/-! Irreducible modules of the spin isotropy cover with prescribed highest weight, stated in the
language of the roots of `K` (no complex Lie-theoretic data in the statement). -/
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
open LieAlgebra LieModule TensorProduct TauCeti Module
open scoped TensorProduct
namespace CartanDetection
namespace CoverModules
open ReductiveModules ToralCartan Manifold TauCeti.Lie ExpAlgebra

/-- The complex-linear functional with real part `φ`, on a space of complex linear forms. -/
def cxOf {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : Dual ℂ W →ₗ[ℝ] ℝ) :
    Dual ℂ W →ₗ[ℂ] ℂ where
  toFun x := (φ x : ℂ) - Complex.I * (φ (Complex.I • x) : ℂ)
  map_add' x y := by simp only [map_add, smul_add]; push_cast; ring
  map_smul' c x := by
    have h1 : c • x = c.re • x + c.im • (Complex.I • x) := by
      ext a
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    have h2 : Complex.I • (c.re • x + c.im • (Complex.I • x)) =
        c.re • (Complex.I • x) - c.im • x := by
      ext a
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul,
        Complex.real_smul]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1, h2, map_add, map_sub, φ.map_smul, φ.map_smul, φ.map_smul, φ.map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im c]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

theorem cxOf_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : Dual ℂ W →ₗ[ℝ] ℝ)
    (x : Dual ℂ W) : cxOf φ x = (φ x : ℂ) - Complex.I * (φ (Complex.I • x) : ℂ) := rfl


/-! ### An abstract coroot dictionary -/

section Abstract
variable {U : Type*} [AddCommGroup U] [Module ℂ U] {ι N : Type*} [Finite ι] [AddCommGroup N]
  [Module ℂ N] (Q : RootPairing ι ℂ (Dual ℂ U) N) [Q.IsRootSystem]
  {W : Type*} [AddCommGroup W] [Module ℝ W] (T : Dual ℂ U →ₗ[ℝ] W) (r : ι → W)
  (γ : ι → W →ₗ[ℝ] ℝ)

/-- **Abstract coroot dictionary.** -/
theorem coroot'_eq_cxOf (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • r i)
    (h2 : ∀ χ, T χ = 0 → T (Complex.I • χ) = 0 → χ = 0) (h3 : ∀ i, γ i (r i) = 2)
    (h4 : ∀ i k, ∃ m, r m = r k - γ i (r k) • r i) (i : ι) :
    Q.coroot' i = cxOf (γ i ∘ₗ T) := by
  have hI (k : ι) : (γ i ∘ₗ T) (Complex.I • Q.root k) = 0 := by
    rw [LinearMap.comp_apply, h1, Complex.I_re, zero_smul, map_zero]
  have hroot (k : ι) : (γ i ∘ₗ T) (Q.root k) = γ i (r k) := by
    rw [LinearMap.comp_apply, ← one_smul ℂ (Q.root k), h1, Complex.one_re, one_smul]
  apply Module.Dual.eq_of_preReflection_mapsTo (x := Q.root i) (Set.finite_range Q.root)
    (RootPairing.IsRootSystem.span_root_eq_top (P := Q))
  · rw [RootPairing.root_coroot'_eq_pairing]; exact RootPairing.pairing_same _ _
  · rintro _ ⟨k, rfl⟩
    exact ⟨Q.reflectionPerm i k, Q.root_reflectionPerm i k⟩
  · rw [cxOf_apply, hI, hroot, h3]; simp
  · rintro _ ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := h4 i k
    refine ⟨m, ?_⟩
    rw [Module.preReflection_apply, cxOf_apply, hI, hroot]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    rw [← sub_eq_zero]
    apply h2
    · rw [map_sub, map_sub, ← one_smul ℂ (Q.root m), ← one_smul ℂ (Q.root k), h1, h1, h1,
        Complex.one_re, one_smul, one_smul, Complex.ofReal_re, hm, sub_self]
    · rw [smul_sub, smul_sub, map_sub, map_sub, smul_smul, h1, h1, h1]
      simp

theorem coroot'_apply_of (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • r i)
    (h2 : ∀ χ, T χ = 0 → T (Complex.I • χ) = 0 → χ = 0) (h3 : ∀ i, γ i (r i) = 2)
    (h4 : ∀ i k, ∃ m, r m = r k - γ i (r k) • r i) (i : ι) (χ : Dual ℂ U)
    (hχ : T (Complex.I • χ) = 0) : Q.coroot' i χ = ((γ i (T χ) : ℝ) : ℂ) := by
  rw [coroot'_eq_cxOf Q T r γ h1 h2 h3 h4, cxOf_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hχ, map_zero]
  simp

theorem T_reflection (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • r i)
    (h2 : ∀ χ, T χ = 0 → T (Complex.I • χ) = 0 → χ = 0) (h3 : ∀ i, γ i (r i) = 2)
    (h4 : ∀ i k, ∃ m, r m = r k - γ i (r k) • r i) (i : ι) (χ : Dual ℂ U) :
    T (Q.reflection i χ) = T χ - γ i (T χ) • r i := by
  rw [RootPairing.reflection_apply, map_sub, h1, coroot'_eq_cxOf Q T r γ h1 h2 h3 h4, cxOf_apply]
  simp

/-- **Abstract Weyl group transfer.** -/
theorem exists_weyl_transfer {κ N' : Type*} [AddCommGroup N'] [Module ℝ N']
    (R : RootPairing κ ℝ W N') (e : ι → κ)
    (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • R.root (e i))
    (h2 : ∀ χ, T χ = 0 → T (Complex.I • χ) = 0 → χ = 0)
    (h4 : ∀ i k, ∃ m, R.root (e m) = R.root (e k) - R.coroot' (e i) (R.root (e k)) • R.root (e i))
    (c : W) (hc : ∀ i, R.coroot' (e i) c = 0) (w : Q.weylGroup) :
    ∃ u : R.weylGroup, (∀ χ : Dual ℂ U, T (w • χ) + c = u • (T χ + c)) ∧
      ∀ (z : ℂ) (χ : Dual ℂ U), w • (z • χ) = z • (w • χ) := by
  have h3 : ∀ i, R.coroot' (e i) (R.root (e i)) = 2 := fun i => by
    rw [RootPairing.root_coroot'_eq_pairing]; exact RootPairing.pairing_same _ _
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    refine ⟨RootPairing.weylGroup.ofIdx R (e i), fun χ => ?_, fun z χ => ?_⟩
    · change T (RootPairing.Equiv.reflection Q i • χ) + c = RootPairing.Equiv.reflection R (e i) • _
      rw [RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
        T_reflection Q T (fun i => R.root (e i)) (fun i => R.coroot' (e i)) h1 h2 h3 h4,
        RootPairing.reflection_apply, map_add, hc, add_zero]
      abel
    · change RootPairing.Equiv.reflection Q i • (z • χ) = z • (RootPairing.Equiv.reflection Q i • χ)
      rw [RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul, map_smul]
  | one =>
    refine ⟨1, fun χ => ?_, fun z χ => ?_⟩
    · change T ((1 : RootPairing.Aut Q) • χ) + c = (1 : R.weylGroup) • _
      rw [one_smul, one_smul]
    · change (1 : RootPairing.Aut Q) • (z • χ) = z • ((1 : RootPairing.Aut Q) • χ)
      rw [one_smul, one_smul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨ux, hux, hlx⟩ := ihx
    obtain ⟨uy, huy, hly⟩ := ihy
    refine ⟨ux * uy, fun χ => ?_, fun z χ => ?_⟩
    · change T ((x * y) • χ) + c = _
      rw [mul_smul, mul_smul]
      exact (hux _).trans (congrArg (ux • ·) (huy χ))
    · change (x * y) • (z • χ) = z • ((x * y) • χ)
      rw [mul_smul, mul_smul]
      exact (congrArg (x • ·) (hly z χ)).trans (hlx z _)

section Numerator
variable [Q.IsCrystallographic] [Q.IsReduced] (b : Q.Base)

theorem T_weylVector (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • r i) :
    T (TauCeti.weylVector Q b) = ∑ i ∈ posRootsFinset Q b, (1 / 2 : ℝ) • r i := by
  rw [weylVector_def, twoWeylVector_def, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1]
  congr 1
  simp [invOf_eq_inv]

theorem T_I_weylVector (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • r i) :
    T (Complex.I • TauCeti.weylVector Q b) = 0 := by
  rw [weylVector_def, twoWeylVector_def, Finset.smul_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_smul, h1]
  simp [invOf_eq_inv]

theorem T_dotAction (w : Q.weylGroup) (lam : Dual ℂ U) :
    T (dotAction Q b w lam) = T (w • (lam + TauCeti.weylVector Q b)) - T (TauCeti.weylVector Q b) := by
  rw [dotAction_def, map_sub]

theorem weylSign_ofIdx_mul (i : ι) (w : Q.weylGroup) :
    weylSign Q b (RootPairing.weylGroup.ofIdx Q i * w) = -weylSign Q b w := by
  rw [map_mul, weylSign_ofIdx, neg_one_mul]

theorem weylSign_ofIdx_mul_cast (i : ι) (w : Q.weylGroup) :
    ((weylSign Q b (RootPairing.weylGroup.ofIdx Q i * w) : ℤ) : ℂ) = -((weylSign Q b w : ℤ) : ℂ) := by
  rw [weylSign_ofIdx_mul, Units.val_neg, Int.cast_neg]

theorem ofIdx_mul_smul (i : ι) (w : Q.weylGroup) (χ : Dual ℂ U) :
    (RootPairing.weylGroup.ofIdx Q i * w) • χ = Q.reflection i (w • χ) := by
  rw [mul_smul]; rfl

open scoped Classical in
theorem coeff_weylNumerator_self [Fintype Q.weylGroup] (lam : Dual ℂ U) :
    (((weylNumerator Q b lam).coeff lam : ℤ) : ℂ) =
      ∑ w : Q.weylGroup, if w • (lam + TauCeti.weylVector Q b) = lam + TauCeti.weylVector Q b
        then ((weylSign Q b w : ℤ) : ℂ) else 0 := by
  rw [weylNumerator_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, dotAction_def, sub_eq_iff_eq_add]
  split_ifs <;> simp

end Numerator

section Final
variable [Q.IsCrystallographic] [Q.IsReduced] (b : Q.Base) [Fintype Q.weylGroup]
  {κ N' : Type*} [AddCommGroup N'] [Module ℝ N'] (R : RootPairing κ ℝ W N') (e : ι → κ)
  (h1 : ∀ (z : ℂ) i, T (z • Q.root i) = z.re • R.root (e i))
  (h2 : ∀ χ, T χ = 0 → T (Complex.I • χ) = 0 → χ = 0)
  (h4 : ∀ i k, ∃ m, R.root (e m) = R.root (e k) - R.coroot' (e i) (R.root (e k)) • R.root (e i))
  (c : W) (hc : ∀ i, R.coroot' (e i) c = 0)
include h1 h2 h4 hc

theorem eq_of_T_eq (w : Q.weylGroup) (Λ : Dual ℂ U) (hΛ : T (Complex.I • Λ) = 0)
    (h : T (w • Λ) + c = T Λ + c) : w • Λ = Λ := by
  have ht := exists_weyl_transfer Q T R e h1 h2 h4 c hc w
  rcases ht with ⟨u, hu, hl⟩
  have hu0 : u • c = c := by
    have := hu 0
    rw [smul_zero, map_zero, zero_add] at this
    exact this.symm
  have hw : T (w • (Complex.I • Λ)) = 0 := by
    have := hu (Complex.I • Λ)
    rw [hΛ, zero_add, hu0] at this
    exact add_eq_right.mp this
  apply sub_eq_zero.mp
  apply h2
  · rw [map_sub]; exact sub_eq_zero.mpr (add_right_cancel h)
  · rw [smul_sub, map_sub, ← hl, hw, hΛ, sub_zero]

theorem T_ofIdx_mul_smul (i : ι) (w : Q.weylGroup) (Λ : Dual ℂ U) :
    T ((RootPairing.weylGroup.ofIdx Q i * w) • Λ) + c =
      (T (w • Λ) + c) - R.coroot' (e i) (T (w • Λ) + c) • R.root (e i) := by
  have h3 : ∀ i, R.coroot' (e i) (R.root (e i)) = 2 := fun i => by
    rw [RootPairing.root_coroot'_eq_pairing]; exact RootPairing.pairing_same _ _
  rw [ofIdx_mul_smul, T_reflection Q T (fun i => R.root (e i)) (fun i => R.coroot' (e i)) h1 h2 h3 h4,
    map_add, hc, add_zero]
  abel

/-- The Weyl numerator, transported and shifted, as a signed sum over the linear orbit of
`λ + ρ`. -/
theorem shifted_numerator (φ : AddMonoidAlgebra ℤ (Dual ℂ U) →+* AddMonoidAlgebra ℂ W)
    (hφ : ∀ χ n, φ (AddMonoidAlgebra.single χ n) = AddMonoidAlgebra.single (T χ) (n : ℂ))
    (lam : Dual ℂ U) (ρ' : W) (hρ : T (TauCeti.weylVector Q b) = ρ') :
    AddMonoidAlgebra.single (ρ' + c) (1 : ℂ) * φ (weylNumerator Q b lam) =
      ∑ w : Q.weylGroup, AddMonoidAlgebra.single (T (w • (lam + TauCeti.weylVector Q b)) + c)
        ((weylSign Q b w : ℤ) : ℂ) := by
  rw [weylNumerator_def, map_sum, Finset.mul_sum, ← hρ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hφ, AddMonoidAlgebra.single_mul_single, one_mul, T_dotAction]
  congr 1
  abel

open scoped Classical in
theorem sum_ite_eq_coeff (lam : Dual ℂ U) (hlam : T (Complex.I • lam) = 0) (ν₀ : W)
    (hν : T (lam + TauCeti.weylVector Q b) + c = ν₀) :
    (∑ w : Q.weylGroup, if T (w • (lam + TauCeti.weylVector Q b)) + c = ν₀
      then ((weylSign Q b w : ℤ) : ℂ) else 0) =
      (((weylNumerator Q b lam).coeff lam : ℤ) : ℂ) := by
  have hΛ : T (Complex.I • (lam + TauCeti.weylVector Q b)) = 0 := by
    rw [smul_add, map_add, hlam, zero_add]
    exact T_I_weylVector Q T (fun i => R.root (e i)) b h1
  rw [coeff_weylNumerator_self, ← hν]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w • (lam + TauCeti.weylVector Q b) = lam + TauCeti.weylVector Q b
  · simp [hw]
  · have h' : ¬ (T (w • (lam + TauCeti.weylVector Q b)) + c = T (lam + TauCeti.weylVector Q b) + c) :=
      fun h => hw (eq_of_T_eq Q T R e h1 h2 h4 c hc w _ hΛ h)
    simp only [hw, h', ite_false]

end Final

end Abstract


/-! ### Recognising Weyl numerators of `K` -/

section KSide
variable {X : SymmetricSpace} {P : Presentation X}

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

open scoped Classical in
theorem coeff_sum_single {G : Type*} [Fintype G] (F : G → Weight P) (s : G → ℂ) (ν : Weight P) :
    (∑ g, AddMonoidAlgebra.single (F g) (s g) : AddMonoidAlgebra ℂ (Weight P)).coeff ν =
      ∑ g, if F g = ν then s g else 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

open scoped Classical in
/-- **Recognition of a Weyl numerator of `K`.** A signed sum of exponentials whose exponents are
`W_K`-conjugates of a weight `ν₀` of the open chamber, which is alternating under the reflections
of `K` and has coefficient `1` at `ν₀`, is the Weyl numerator of `ν₀`. -/
theorem eq_weylNum_of {G : Type*} [Fintype G] (F : G → Weight P) (s : G → ℂ) (ν₀ : Weight P)
    (hν₀ : ν₀ ∈ openChamberK P) (hF : ∀ g, ∃ u : WK P, F g = u • ν₀)
    (hanti : ∀ α : Φ, ∃ σ : G ≃ G, ∀ g,
      F (σ g) = F g ∘ₗ (rootReflection α).toLinearMap ∧ s (σ g) = -s g)
    (hcoef : (∑ g, if F g = ν₀ then s g else 0) = 1) :
    ∑ g, AddMonoidAlgebra.single (F g) (s g) = weylNum ν₀ := by
  set J : AddMonoidAlgebra ℂ (Weight P) := ∑ g, AddMonoidAlgebra.single (F g) (s g) with hJ
  have hA : IsAntiK J := by
    intro α
    obtain ⟨σ, hσ⟩ := hanti α
    rw [hJ, map_sum]
    simp only [comapDual_single]
    have h (g : G) : AddMonoidAlgebra.single (F g ∘ₗ (rootReflection α).toLinearMap) (s g) =
        -AddMonoidAlgebra.single (F (σ g)) (s (σ g)) := by
      rw [(hσ g).1, (hσ g).2, AddMonoidAlgebra.single_neg, neg_neg]
    rw [Finset.sum_congr rfl (fun g _ => h g), Finset.sum_neg_distrib,
      Equiv.sum_comp σ (fun g => AddMonoidAlgebra.single (F g) (s g))]
  have hcoef' (ν : Weight P) : J.coeff ν = ∑ g, if F g = ν then s g else 0 :=
    coeff_sum_single F s ν
  have hfilt : J.coeff.support.filter (· ∈ openChamberK P) = {ν₀} := by
    ext ν
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hν⟩
      rw [hcoef'] at hne
      obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hFg : F g = ν := by
        by_contra h; exact hg (ite_eq_right_iff.mpr fun h' => absurd h' h)
      obtain ⟨u, hu⟩ := hF g
      have hu1 : u = 1 := eq_one_of_smul_mem_openChamberK hν₀ (by
        rw [← hu, hFg]
        exact RootPairing.openDominantChamber_subset_dominantChamber _ _ hν)
      rw [← hFg, hu, hu1, one_smul]
    · rintro rfl
      refine ⟨?_, hν₀⟩
      rw [hcoef', hcoef]; exact one_ne_zero
  rw [hA.eq_sum_weylNum, hfilt, Finset.sum_singleton, hcoef', hcoef, one_smul]

end KSide


/-! ### Irreducibility of the induced representation -/

section Irred
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
  {M : Type} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M] [LieModule ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M]

theorem rep_irreducible [LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M]
    (c : Dual ℝ (center ℝ L)) (W : Submodule ℂ M) (hW : ∀ a, ∀ x ∈ W, rep (M := M) c a x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hD (a : derivedSeries ℝ L 1) (x : M) (hx : x ∈ W) :
      ⁅((1 : ℂ) ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] derivedSeries ℝ L 1), x⁆ ∈ W := by
    have h := hW (a : L) x hx
    rw [rep_apply, zPart_of_mem a.prop, map_zero, Complex.ofReal_zero, mul_zero, zero_smul,
      add_zero] at h
    have he : dPart (a : L) = a := Subtype.ext (dPart_of_mem a.prop)
    rwa [he] at h
  let N : LieSubmodule ℂ (ℂ ⊗[ℝ] derivedSeries ℝ L 1) M :=
    { W with
      lie_mem := by
        intro y x hx
        induction y using TensorProduct.inductionOn with
        | tmul z a =>
          have : (z ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] derivedSeries ℝ L 1) = z • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [this]
          have h := W.smul_mem z (hD a x hx)
          rwa [← smul_lie] at h
        | add y y' hy hy' => rw [add_lie]; exact W.add_mem hy hy' }
  have hN : (N : Submodule ℂ M) = W := rfl
  rcases IsSimpleOrder.eq_bot_or_eq_top N with h | h
  · left; rw [← hN, h]; rfl
  · right; rw [← hN, h]; rfl

end Irred


section Coeff
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
  {t : LieSubalgebra ℝ L} [IsLieAbelian (dTorus t)] [(dTorus t).IsCartanSubalgebra]
  (b : (IsKilling.rootSystem (complexSub (dTorus t))).Base) (f : Dual ℝ t)

theorem coeff_weylNumerator_hwC [FiniteDimensional ℂ (HWMod b f)]
    [Fintype (IsKilling.rootSystem (complexSub (dTorus t))).weylGroup] :
    (((weylNumerator (IsKilling.rootSystem (complexSub (dTorus t))) b (hwC f)).coeff (hwC f) : ℤ)
      : ℂ) = 1 := by
  rw [← formalCharacter_mul_weylDenominator_eq_weylNumerator
    (isHighestWeightVector_irreducibleQuotientGenerator b (hwC f))
    (lieSpan_irreducibleQuotientGenerator_eq_top b (hwC f)),
    coeff_formalCharacter_mul_weylDenominator_eq_one_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_irreducibleQuotientGenerator b (hwC f))
    (lieSpan_irreducibleQuotientGenerator_eq_top b (hwC f)), Int.cast_one]

end Coeff

section Cover
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} (P : Presentation X)

local notation "PK" => IsKilling.rootSystem (complexSub (dTorus (torusK P)))
local notation "VC" => Dual ℂ (complexSub (dTorus (torusK P)))

/-- Transport of complex weights of the derived Cartan to real weights of `Lie(T_K)`. -/
def tr : VC →ₗ[ℝ] Weight P := (dualT P).toLinearMap ∘ₗ toReal (torusK_central P)

theorem tr_apply (χ : VC) (u : torusLie P) :
    tr P χ u = (χ (torusReal _ (dProj (torusK_central P) ((torusEquiv P).symm u)))).im := rfl

theorem tr_I_apply (χ : VC) (u : torusLie P) :
    tr P (Complex.I • χ) u =
      (χ (torusReal _ (dProj (torusK_central P) ((torusEquiv P).symm u)))).re := by
  change (Complex.I * χ (torusReal _ (dProj (torusK_central P) ((torusEquiv P).symm u)))).im = _
  simp

theorem tr_I_eq_zero {χ : VC} (h : ∀ x, (χ (torusReal _ x)).re = 0) :
    tr P (Complex.I • χ) = 0 := by
  ext u; rw [tr_I_apply, h]; rfl

theorem eq_zero_of_tr {χ : VC} (h1 : tr P χ = 0) (h2 : tr P (Complex.I • χ) = 0) : χ = 0 := by
  apply form_zero
  intro x
  have e1 := LinearMap.congr_fun h1 (torusEquiv P (dIncl x))
  have e2 := LinearMap.congr_fun h2 (torusEquiv P (dIncl x))
  rw [tr_apply, LinearEquiv.symm_apply_apply, dProj_dIncl] at e1
  rw [tr_I_apply, LinearEquiv.symm_apply_apply, dProj_dIncl] at e2
  exact Complex.ext e2 e1

theorem tr_root (j : (complexSub (dTorus (torusK P))).root) : tr P ((PK).root j) = realRootK P j := rfl

theorem tr_smul_root (z : ℂ) (j : (complexSub (dTorus (torusK P))).root) : tr P (z • (PK).root j) = z.re • realRootK P j := by
  ext u
  rw [tr_apply, LinearMap.smul_apply, smul_eq_mul,
    root_torusReal (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P), LinearMap.smul_apply,
    realRootK_apply, smul_eq_mul]
  simp

/-- `χ ↦ (tr χ)(α^∨)` for the real root `α` of `j`. -/
def phi (j : (complexSub (dTorus (torusK P))).root) : VC →ₗ[ℝ] ℝ :=
  Module.Dual.eval ℝ (torusLie P) (corootK (realRootK P j)) ∘ₗ tr P

theorem phi_apply (j : (complexSub (dTorus (torusK P))).root) (χ : VC) :
    phi P j χ = tr P χ (corootK (realRootK P j)) := rfl

theorem phi_I_root (j k : (complexSub (dTorus (torusK P))).root) :
    phi P j (Complex.I • (PK).root k) = 0 := by
  rw [phi_apply, tr_smul_root, Complex.I_re, zero_smul]; rfl

/-! ### Coroots of `K` lie in the derived part -/

theorem B_derived_center {d : KL P} (hd : d ∈ derivedSeries ℝ (KL P) 1) {z : KL P}
    (hz : z ∈ center ℝ (KL P)) : P.B (cD P d) (cD P z) = 0 := by
  have h : d ∈ (⁅(⊤ : LieIdeal ℝ (KL P)), (⊤ : LieIdeal ℝ (KL P))⁆ : LieIdeal ℝ (KL P)) := by
    rwa [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hd
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at h
  clear hd
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, -, b, -, rfl⟩ := hx
    have hbz : ⁅b, z⁆ = 0 := by
      rw [LieModule.mem_maxTrivSubmodule] at hz
      exact hz b
    have hm : P.B (cD P ⁅a, b⁆) (cD P z) = P.B (cD P a) (cD P ⁅b, z⁆) := by
      rw [LieHom.map_lie, LieHom.map_lie]; exact metric_bracket P _ _ _
    rw [hm, hbz, map_zero, map_zero]
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]

theorem realRootK_zIncl (j : (complexSub (dTorus (torusK P))).root) (z : center ℝ (KL P)) :
    realRootK P j (torusEquiv P (zIncl (torusK_central P) z)) = 0 := by
  rw [realRootK_apply, LinearEquiv.symm_apply_apply]
  have : dProj (torusK_central P) (zIncl (torusK_central P) z) = 0 := by
    apply Subtype.ext; apply Subtype.ext
    rw [dProj_coe]
    exact congrArg Subtype.val (dPart_of_center z.prop)
  rw [this, map_zero]

/-- The coroot of `K` of a real root has no central component. -/
theorem zProj_corootK (j : (complexSub (dTorus (torusK P))).root) :
    zProj ((torusEquiv P).symm (corootK (realRootK P j))) = 0 := by
  set c := (torusEquiv P).symm (corootK (realRootK P j)) with hcdef
  have hcD : cD P (c : KL P) = (corootK (realRootK P j) : P.group.E) := by
    rw [← torusEquiv_coe, hcdef, LinearEquiv.apply_symm_apply]
  have horth (z : center ℝ (KL P)) : P.B (cD P (c : KL P)) (cD P (z : KL P)) = 0 := by
    have e : (corootK (realRootK P j) : P.group.E) =
        (2 / realRootK P j (weightSharp P (realRootK P j))) •
          (weightSharp P (realRootK P j) : P.group.E) := by
      rw [corootK, Submodule.coe_smul]
    have := weightSharp_spec P (realRootK P j) (torusEquiv P (zIncl (torusK_central P) z))
    rw [realRootK_zIncl, torusEquiv_coe] at this
    rw [hcD, e]
    erw [LinearMap.BilinForm.smul_left]
    erw [this, mul_zero]
  set z0 : center ℝ (KL P) := zPart (c : KL P)
  have hsplit := zPart_add_dPart (c : KL P)
  have h1 := horth z0
  have h2 : P.B (cD P (c : KL P)) (cD P (z0 : KL P)) =
      P.B (cD P (z0 : KL P)) (cD P (z0 : KL P)) +
        P.B (cD P (dPart (c : KL P) : KL P)) (cD P (z0 : KL P)) := by
    have h3 : cD P (c : KL P) = cD P (z0 : KL P) + cD P (dPart (c : KL P) : KL P) := by
      rw [← map_add]; exact congrArg (cD P) hsplit.symm
    rw [h3]; exact LinearMap.BilinForm.add_left (B := P.B) _ _ _
  rw [h2, B_derived_center P (dPart (c : KL P)).prop z0.prop, add_zero] at h1
  have hz0 : (z0 : KL P) = 0 := by
    by_contra hne
    have hne' : cD P (z0 : KL P) ≠ 0 := fun h => hne (cD_injective P (h.trans (map_zero _).symm))
    exact (P.posB _ hne').ne' h1
  exact Subtype.ext hz0

/-! ### Concrete dictionary -/

/-- The root of `K` attached to a root of the derived Cartan. -/
def eK (j : (complexSub (dTorus (torusK P))).root) : RootIdx P := ⟨realRootK P j, realRootK_mem P j⟩

theorem h4K (i k : (complexSub (dTorus (torusK P))).root) : ∃ m,
    realRootK P m = realRootK P k -
      (rootPairingK P).coroot' (eK P i) (realRootK P k) • realRootK P i :=
  exists_realRootK_eq P _ (refl_mem_rootsK (realRootK_mem P i) (realRootK_mem P k))

theorem tr_reflection (j : (complexSub (dTorus (torusK P))).root) (χ : VC) :
    tr P ((PK).reflection j χ) =
      tr P χ - tr P χ (corootK (realRootK P j)) • realRootK P j :=
  T_reflection (PK) (tr P) (realRootK P) (fun i => (rootPairingK P).coroot' (eK P i))
    (tr_smul_root P) (fun _ => eq_zero_of_tr P) (fun i => self_corootK (realRootK_mem P i).1)
    (h4K P) j χ

theorem coroot'_PK (j : (complexSub (dTorus (torusK P))).root) :
    (PK).coroot' j = cxOf ((rootPairingK P).coroot' (eK P j) ∘ₗ tr P) :=
  coroot'_eq_cxOf (PK) (tr P) (realRootK P) (fun i => (rootPairingK P).coroot' (eK P i))
    (tr_smul_root P) (fun _ => eq_zero_of_tr P) (fun i => self_corootK (realRootK_mem P i).1)
    (h4K P) j

theorem coroot'_PK_apply (j : (complexSub (dTorus (torusK P))).root) (χ : VC)
    (hχ : tr P (Complex.I • χ) = 0) :
    (PK).coroot' j χ = ((tr P χ (corootK (realRootK P j)) : ℝ) : ℂ) :=
  coroot'_apply_of (PK) (tr P) (realRootK P) (fun i => (rootPairingK P).coroot' (eK P i))
    (tr_smul_root P) (fun _ => eq_zero_of_tr P) (fun i => self_corootK (realRootK_mem P i).1)
    (h4K P) j χ hχ

theorem weyl_transfer (c : Weight P)
    (hc : ∀ j : (complexSub (dTorus (torusK P))).root, c (corootK (realRootK P j)) = 0)
    (w : (PK).weylGroup) :
    ∃ u : WK P, (∀ χ : VC, tr P (w • χ) + c = u • (tr P χ + c)) ∧
      ∀ (z : ℂ) (χ : VC), w • (z • χ) = z • (w • χ) :=
  exists_weyl_transfer (PK) (tr P) (rootPairingK P) (eK P) (tr_smul_root P)
    (fun _ => eq_zero_of_tr P) (h4K P) c hc w

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

theorem realRootK_mem_Phi {j : (complexSub (dTorus (torusK P))).root}
    (hj : j ∈ (adaptedBaseK P).support) : realRootK P j ∈ Φ :=
  (positiveRootsK_finite P).mem_toFinset.mpr (realRootK_mem_positiveRootsK P (by
    rw [TauCeti.mem_posRoots]; exact (adaptedBaseK P).isPos_of_mem_support hj))

theorem tr_hwC_corootK (f : Dual ℝ (torusK P)) (j : (complexSub (dTorus (torusK P))).root) :
    tr P (hwC f) (corootK (realRootK P j)) = dualT P f (corootK (realRootK P j)) := by
  have := toReal_hwC_add (torusK_central P) f ((torusEquiv P).symm (corootK (realRootK P j)))
  rw [zProj_corootK, map_zero, map_zero, add_zero] at this
  exact this

theorem dominance_aux (f : Dual ℝ (torusK P))
    (hint : ∀ α : Φ, ∃ n : ℕ, dualT P f (corootK (α : Weight P)) = n)
    (j : (complexSub (dTorus (torusK P))).root) (hj : j ∈ (adaptedBaseK P).support) :
    ∃ n : ℕ, (PK).coroot' j (hwC f) = n := by
  obtain ⟨n, hn⟩ := hint ⟨_, realRootK_mem_Phi P hj⟩
  refine ⟨n, ?_⟩
  rw [coroot'_PK_apply P j (hwC f) (tr_I_eq_zero P (hwC_re f)), tr_hwC_corootK, hn]
  push_cast; rfl

theorem dominance_aux' (f : Dual ℝ (torusK P))
    (hint : ∀ α : Φ, ∃ n : ℕ, dualT P f (corootK (α : Weight P)) = n) :
    ∀ j ∈ (adaptedBaseK P).support, ∃ n : ℕ, hwC f ((PK).coroot j) = n := by
  intro j hj
  have h := dominance_aux P f hint j hj
  simp only [TauCeti.rootSystem_coroot'_apply] at h
  exact h

/-- **Dominance dictionary.** -/
theorem isDominantIntegral_of (f : Dual ℝ (torusK P))
    (hint : ∀ α : Φ, ∃ n : ℕ, dualT P f (corootK (α : Weight P)) = n) :
    IsDominantIntegral (adaptedBaseK P) (hwC f) :=
  isDominantIntegral_iff.mpr (dominance_aux' P f hint)

/-! ### Concrete numerator identities -/

noncomputable instance fintypeWeylPK : Fintype (PK).weylGroup :=
  haveI := RootPairing.finite_weylGroup (PK)
  Fintype.ofFinite _

theorem rhoK_eq : ReductiveModules.rhoK P = rhoK P := by
  classical
  rw [ReductiveModules.rhoK, rhoK, positiveRootsK_eq_image,
    Finset.sum_image (fun i _ j _ h => realRootK_injective P h), Finset.smul_sum]

theorem tr_weylVector :
    tr P (TauCeti.weylVector (PK) (adaptedBaseK P)) = rhoK P := by
  rw [← rhoK_eq]
  exact T_weylVector (PK) (tr P) (realRootK P) (adaptedBaseK P) (tr_smul_root P)

/-- The central character, which kills the coroots of `K`. -/
def cK (f : Dual ℝ (torusK P)) : Weight P := dualT P (f ∘ₗ zIncl (torusK_central P) ∘ₗ zProj)

theorem cK_corootK (f : Dual ℝ (torusK P)) (j : (complexSub (dTorus (torusK P))).root) :
    (rootPairingK P).coroot' (eK P j) (cK P f) = 0 := by
  change f (zIncl (torusK_central P) (zProj ((torusEquiv P).symm
    (corootK (realRootK P j))))) = 0
  rw [zProj_corootK, map_zero, map_zero]

theorem tr_hwC_add_cK (f : Dual ℝ (torusK P)) : tr P (hwC f) + cK P f = dualT P f := by
  ext u
  exact toReal_hwC_add (torusK_central P) f ((torusEquiv P).symm u)

open scoped Classical in
theorem sum_to_Phi (n : (complexSub (dTorus (torusK P))).root → ℕ) :
    ∃ n' : Φ → ℕ, ∑ j ∈ (adaptedBaseK P).support, n j • realRootK P j =
      ∑ α : Φ, n' α • (α : Weight P) := by
  refine ⟨fun α => ∑ j ∈ (adaptedBaseK P).support, if realRootK P j = α then n j else 0, ?_⟩
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single ⟨realRootK P j, realRootK_mem_Phi P hj⟩]
  · simp
  · intro α _ hα
    exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h.symm) hα
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tr_Lam (ν₀ : Weight P) (f : Dual ℝ (torusK P)) (hdf : dualT P f = ν₀ - rhoK P) :
    tr P (hwC f + TauCeti.weylVector (PK) (adaptedBaseK P)) + cK P f = ν₀ := by
  rw [map_add, tr_weylVector, add_right_comm, tr_hwC_add_cK, hdf, sub_add_cancel]

open scoped Classical in
/-- **Irreducible modules of the spin isotropy cover.** For a weight `ν₀` of the open chamber of
`K` with `ν₀ - ρ_K` integral on the coroots of `K`, there is an irreducible finite-dimensional
complex representation of `𝔨̂` with a basis of torus weight vectors, whose weights lie below
`ν₀ - ρ_K`, and whose character satisfies the Weyl character formula
`Δ_K · ch = ∑_{w ∈ W_K} sgn(w) e^{w ν₀}`. -/
theorem exists_cover_module (ν₀ : Weight P) (hν₀ : ν₀ ∈ openChamberK P)
    (hint : ∀ α : Φ, ∃ n : ℕ, (ν₀ - rhoK P) (corootK (α : Weight P)) = n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (d : (spinCover P).H.E →ₗ[ℝ] Module.End ℂ V) (ι : Type) (_ : Fintype ι) (v : Basis ι ℂ V)
      (ν : ι → Weight P),
      (∀ a a', d (groupBracket (spinCover P).H a a') = d a * d a' - d a' * d a) ∧
      (∀ i (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P),
        d w (v i) = (Complex.I * (ν i ⟨coverD P w, hw⟩ : ℂ)) • v i) ∧
      (∀ i, ∃ n : Φ → ℕ, ν i = (ν₀ - rhoK P) - ∑ α, n α • (α : Weight P)) ∧
      (∀ W : Submodule ℂ V, (∀ a, ∀ x ∈ W, d a x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      weylElt P * (∑ i, AddMonoidAlgebra.single (ν i) (1 : ℂ)) = weylNum ν₀ := by
  have hc := torusK_central P
  obtain ⟨f, hdf⟩ : ∃ f : Dual ℝ (torusK P), dualT P f = ν₀ - rhoK P :=
    ⟨_, LinearEquiv.apply_symm_apply _ _⟩
  have hd : IsDominantIntegral (adaptedBaseK P) (hwC f) :=
    isDominantIntegral_of P f (by rw [hdf]; exact hint)
  have := finiteDimensional_HWMod (adaptedBaseK P) f hd
  refine ⟨HWMod (adaptedBaseK P) f, inferInstance, inferInstance, inferInstance, hwRep hc (adaptedBaseK P) f,
    WIdx (adaptedBaseK P) f, inferInstance, wBasis (adaptedBaseK P) f,
    fun i => dualT P (wt hc (adaptedBaseK P) f i),
    fun a a' => hwRep_lie hc (adaptedBaseK P) f a a', ?_, ?_, ?_, ?_⟩
  · intro i w hw
    beta_reduce
    rw [dualT_apply P _ w hw]
    exact hwRep_wBasis hc (adaptedBaseK P) f (coverB P) (coverB_symm P) (coverB_pos P) (coverB_inv P) i ⟨w, hw⟩
  · intro i
    have h := wt_eq hc (adaptedBaseK P) f i
    rcases h with ⟨n, hn⟩
    rcases sum_to_Phi P n with ⟨n', hn'⟩
    refine ⟨n', ?_⟩
    beta_reduce
    refine (congrArg (dualT P) hn).trans ?_
    rw [map_sub]
    refine congrArg₂ (· - ·) hdf ?_
    rw [map_sum]
    exact (Finset.sum_congr rfl fun j _ => map_nsmul _ _ _).trans hn'
  · intro W hW
    exact rep_irreducible (L := KL P) _ W hW
  · have h := congrArg (AddMonoidAlgebra.mapDomainRingHom ℂ (dualT P).toLinearMap.toAddMonoidHom)
      (weyl_character hc (adaptedBaseK P) f)
    simp only [map_mul, map_sum, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single] at h
    have h' : (∑ i, AddMonoidAlgebra.single (dualT P (wt hc (adaptedBaseK P) f i)) (1 : ℂ)) *
        charMapK P (TauCeti.weylDenominator (PK) (adaptedBaseK P)) =
          AddMonoidAlgebra.single (cK P f) (1 : ℂ) *
            charMapK P (weylNumerator (PK) (adaptedBaseK P) (hwC f)) := h
    refine (weylElt_mul_fch P _ (cK P f) _ h').trans ?_
    refine (shifted_numerator (PK) (tr P) (adaptedBaseK P) (rootPairingK P) (eK P)
      (tr_smul_root P) (fun _ => eq_zero_of_tr P) (h4K P) (cK P f) (cK_corootK P f) (charMapK P)
      (fun χ n => charMapK_single P χ n) (hwC f) (ReductiveModules.rhoK P)
      ((tr_weylVector P).trans (rhoK_eq P).symm)).trans ?_
    have hΛ := tr_Lam P ν₀ f hdf
    refine eq_weylNum_of _ _ ν₀ hν₀ ?_ ?_ ?_
    · intro w
      have ht := weyl_transfer P (cK P f) (cK_corootK P f) w
      rcases ht with ⟨u, hu, -⟩
      exact ⟨u, (hu _).trans (congrArg (u • ·) hΛ)⟩
    · intro α
      have hα := ((mem_Phi_iff _).mp α.2).1
      have hj := exists_realRootK_eq P _ hα
      rcases hj with ⟨j, hj⟩
      have key : ∀ β : Weight P, β - (rootPairingK P).coroot' (eK P j) β •
          (rootPairingK P).root (eK P j) = β ∘ₗ (rootReflection α).toLinearMap := fun β => by
        rw [← sub_corootK_eq_comp]
        change β - β (corootK (realRootK P j)) • realRootK P j = _
        rw [hj]
      refine ⟨Equiv.mulLeft (RootPairing.weylGroup.ofIdx (PK) j), fun g => ⟨?_, ?_⟩⟩
      · exact (T_ofIdx_mul_smul (PK) (tr P) (rootPairingK P) (eK P) (tr_smul_root P)
          (fun _ => eq_zero_of_tr P) (h4K P) (cK P f) (cK_corootK P f) j g _).trans (key _)
      · exact weylSign_ofIdx_mul_cast (PK) (adaptedBaseK P) j g
    · refine (sum_ite_eq_coeff (PK) (tr P) (adaptedBaseK P) (rootPairingK P) (eK P)
        (tr_smul_root P) (fun _ => eq_zero_of_tr P) (h4K P) (cK P f) (cK_corootK P f) (hwC f)
        (tr_I_eq_zero P (hwC_re f)) ν₀ hΛ).trans ?_
      exact coeff_weylNumerator_hwC (adaptedBaseK P) f

end Cover
end CoverModules
end CartanDetection

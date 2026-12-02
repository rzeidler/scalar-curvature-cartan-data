module
public import CartanDetection.Lib.PullbackMul
public import CartanDetection.Lib.FormAlgebraExtras

/-! A bridge between real closed forms, their de Rham classes, and the ring `FormAlg I M ℂ` of
forms with values in `ℂ →L[ℂ] ℂ`: the real closed elements of that ring form a subring, and
taking classes of real parts is a ring homomorphism from it to the de Rham algebra. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

/-! ### Coefficient maps -/

/-- A real number as a complex scalar endomorphism of `ℂ`. -/
def cxC : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ →L[ℂ] ℂ)

theorem cxC_apply (r : ℝ) : cxC r = (r : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  change r • (1 : ℂ →L[ℂ] ℂ) = _
  ext
  simp

/-- Evaluation of an endomorphism of `ℂ` at `1`, as a real-linear map. -/
def evC : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ

theorem evC_apply (a : ℂ →L[ℂ] ℂ) : evC a = a 1 := rfl

/-- The real part of a scalar endomorphism of `ℂ`. -/
def reC : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ := Complex.reCLM.comp evC

theorem reC_apply (a : ℂ →L[ℂ] ℂ) : reC a = (a 1).re := rfl

/-- Complex conjugation of scalar endomorphisms of `ℂ`. -/
def conjC : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).smulRight (1 : ℂ →L[ℂ] ℂ)).comp evC

theorem conjC_apply (a : ℂ →L[ℂ] ℂ) :
    conjC a = (starRingEnd ℂ (a 1)) • (1 : ℂ →L[ℂ] ℂ) := rfl

theorem conjC_mul (a b : ℂ →L[ℂ] ℂ) : conjC a * conjC b = conjC (a * b) := by
  have h : a (b 1) = b 1 * a 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  ext
  simp [conjC_apply, h, mul_comm]

theorem conjC_one : conjC 1 = 1 := by
  ext
  simp [conjC_apply]

theorem reC_cxC (r : ℝ) : reC (cxC r) = r := by
  simp [reC_apply, cxC_apply]

theorem conjC_cxC (r : ℝ) : conjC (cxC r) = cxC r := by
  ext
  simp [conjC_apply, cxC_apply]

theorem cxC_mul (r s : ℝ) : cxC r * cxC s = cxC (r * s) := by
  ext
  simp [cxC_apply]

theorem cxC_reC_of_conjC {a : ℂ →L[ℂ] ℂ} (h : conjC a = a) : cxC (reC a) = a := by
  have h1 : starRingEnd ℂ (a 1) = a 1 := by
    have := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
    simpa [conjC_apply] using this
  ext
  simpa [cxC_apply, reC_apply] using Complex.conj_eq_iff_re.mp h1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Coefficient maps on forms -/

theorem mapCoeff_reC_cxC {n : ℕ} (α : SmoothForm I M ℝ n) :
    SmoothForm.mapCoeff reC (SmoothForm.mapCoeff cxC α) = α := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', reC_cxC]

theorem mapCoeff_conjC_cxC {n : ℕ} (α : SmoothForm I M ℝ n) :
    SmoothForm.mapCoeff conjC (SmoothForm.mapCoeff cxC α) = SmoothForm.mapCoeff cxC α := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply', conjC_cxC]

theorem mapCoeff_cxC_reC {n : ℕ} (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) n)
    (h : SmoothForm.mapCoeff conjC φ = φ) :
    SmoothForm.mapCoeff cxC (SmoothForm.mapCoeff reC φ) = φ := by
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [mapCoeff_apply', mapCoeff_apply']
  refine cxC_reC_of_conjC ?_
  have h2 := mapCoeff_apply' conjC φ x v
  rw [h] at h2
  exact h2.symm

/-! ### Conjugation and the differential, componentwise -/

/-- Complex conjugation on the ring of scalar forms. -/
def conjAlg : FormAlg I M ℂ →+* FormAlg I M ℂ := mapAlg conjC conjC_mul conjC_one

theorem conjAlg_hom (k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) k) :
    conjAlg (hom k φ) = hom k (SmoothForm.mapCoeff conjC φ) :=
  mapAlg_hom conjC conjC_mul conjC_one k φ

theorem conjAlg_dAlg (z : FormAlg I M ℂ) : conjAlg (dAlg z) = dAlg (conjAlg z) :=
  mapAlg_dAlg conjC conjC_mul conjC_one z

theorem conjAlg_apply_hom (j k : ℕ) (φ : SmoothForm I M (ℂ →L[ℂ] ℂ) j) :
    (conjAlg (hom j φ)) k = SmoothForm.mapCoeff conjC ((hom j φ) k) := by
  classical
  rw [conjAlg_hom]
  by_cases h : j = k
  · subst h
    exact (DirectSum.of_eq_same (β := EndForms I M ℂ) j _).trans
      (congrArg _ (DirectSum.of_eq_same (β := EndForms I M ℂ) j φ).symm)
  · have h' : k ≠ j := fun e => h e.symm
    exact (DirectSum.of_eq_of_ne (β := EndForms I M ℂ) j k _ h').trans (by
      rw [show (hom j φ) k = 0 from DirectSum.of_eq_of_ne (β := EndForms I M ℂ) j k φ h']
      exact (LinearMap.map_zero (SmoothForm.mapCoeff (I := I) (M := M) (k := k) conjC)).symm)

theorem conjAlg_apply (z : FormAlg I M ℂ) (n : ℕ) :
    (conjAlg z) n = SmoothForm.mapCoeff conjC (z n) := by
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply]
    exact (LinearMap.map_zero (SmoothForm.mapCoeff (I := I) (M := M) (k := n) conjC)).symm
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb]
    exact (LinearMap.map_add (SmoothForm.mapCoeff (I := I) (M := M) (k := n) conjC) _ _).symm
  | of j φ => exact conjAlg_apply_hom j n φ

section DApply
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem dAlg_apply_succ_hom (j n : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) j) :
    (dAlg (hom j φ)) (n + 1) = mextDerivₗ I n ((hom j φ) n) := by
  classical
  rw [dAlg_hom]
  by_cases h : j = n
  · subst h
    exact (DirectSum.of_eq_same (β := EndForms I M V) (j + 1) _).trans
      (congrArg _ (DirectSum.of_eq_same (β := EndForms I M V) j φ).symm)
  · have h' : n ≠ j := fun e => h e.symm
    have h'' : n + 1 ≠ j + 1 := fun e => h' (Nat.succ_injective e)
    exact (DirectSum.of_eq_of_ne (β := EndForms I M V) (j + 1) (n + 1) _ h'').trans (by
      rw [show (hom j φ) n = 0 from DirectSum.of_eq_of_ne (β := EndForms I M V) j n φ h']
      exact (LinearMap.map_zero (mextDerivₗ I (F := V →L[ℂ] V) n)).symm)

theorem dAlg_apply_succ (z : FormAlg I M V) (n : ℕ) :
    (dAlg z) (n + 1) = mextDerivₗ I n (z n) := by
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
    exact (LinearMap.map_zero (mextDerivₗ I (F := V →L[ℂ] V) n)).symm
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb]
    exact (LinearMap.map_add (mextDerivₗ I (F := V →L[ℂ] V) n) _ _).symm
  | of j φ => exact dAlg_apply_succ_hom j n φ

theorem dAlg_apply_zero_hom (j : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) j) :
    (dAlg (hom j φ)) 0 = 0 := by
  classical
  rw [dAlg_hom]
  exact DirectSum.of_eq_of_ne (β := EndForms I M V) (j + 1) 0 _ (Nat.succ_ne_zero j).symm

theorem dAlg_apply_zero (z : FormAlg I M V) : (dAlg z) 0 = 0 := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, add_zero]
  | of j φ => exact dAlg_apply_zero_hom j φ

end DApply

/-! ### Real forms inside the complex scalar ring -/

/-- A real form as a homogeneous element of the complex scalar form ring. -/
def cx (n : ℕ) (α : SmoothForm I M ℝ n) : FormAlg I M ℂ := hom n (SmoothForm.mapCoeff cxC α)

theorem cx_add (n : ℕ) (α β : SmoothForm I M ℝ n) : cx n (α + β) = cx n α + cx n β :=
  (congrArg (hom n) (LinearMap.map_add
    (SmoothForm.mapCoeff (I := I) (M := M) (k := n) cxC) α β)).trans (hom_add n _ _)

theorem cx_zero (n : ℕ) : cx n (0 : SmoothForm I M ℝ n) = 0 :=
  (congrArg (hom n) (LinearMap.map_zero
    (SmoothForm.mapCoeff (I := I) (M := M) (k := n) cxC))).trans (hom_zero n)

theorem cx_wedge {i j : ℕ} (α : SmoothForm I M ℝ i) (β : SmoothForm I M ℝ j) :
    cx (i + j) (SmoothForm.wedge α β) = cx i α * cx j β := by
  rw [cx, cx, cx, hom_mul_hom, SmoothForm.wedge_def,
    wedgeWith_mapCoeff_of (mulR (V := ℂ)) (ContinuousLinearMap.mul ℝ ℝ) cxC cxC cxC
      (fun a b => cxC_mul a b)]

theorem conjAlg_cx (n : ℕ) (α : SmoothForm I M ℝ n) : conjAlg (cx n α) = cx n α :=
  (conjAlg_hom n _).trans (congrArg (hom n) (mapCoeff_conjC_cxC α))

theorem dAlg_cx {n : ℕ} {α : SmoothForm I M ℝ n} (h : α ∈ closedForms I M n) :
    dAlg (cx n α) = 0 := by
  rw [cx, dAlg_hom, SmoothForm.mextDerivₗ_mapCoeff,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I α).mp h, map_zero]
  exact hom_zero (n + 1)

theorem cx_apply_same (n : ℕ) (α : SmoothForm I M ℝ n) :
    (cx n α) n = SmoothForm.mapCoeff cxC α := by
  classical
  exact DirectSum.of_eq_same (β := EndForms I M ℂ) n _

theorem cx_apply_of_ne {n k : ℕ} (h : k ≠ n) (α : SmoothForm I M ℝ n) : (cx n α) k = 0 := by
  classical
  exact DirectSum.of_eq_of_ne (β := EndForms I M ℂ) n k _ h

/-! ### The subring of real closed elements -/

/-- The real closed elements of the complex scalar form ring. -/
def realClosed : Subring (FormAlg I M ℂ) where
  carrier := {z | conjAlg z = z ∧ dAlg z = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [map_mul, ha, hb], ?_⟩
    rw [isGradedDerivation.leibniz, ha', hb', zero_mul, mul_zero, add_zero]
  one_mem' := ⟨map_one _, GradedDifferential.D_one isGradedDerivation⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [map_add, ha, hb], by rw [map_add, ha', hb', add_zero]⟩
  zero_mem' := ⟨map_zero _, map_zero _⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by rw [map_neg, ha], by rw [map_neg, ha', neg_zero]⟩

theorem mem_realClosed {z : FormAlg I M ℂ} :
    z ∈ realClosed ↔ conjAlg z = z ∧ dAlg z = 0 := Iff.rfl

theorem cx_mem_realClosed {n : ℕ} {α : SmoothForm I M ℝ n} (h : α ∈ closedForms I M n) :
    cx n α ∈ realClosed (I := I) (M := M) := ⟨conjAlg_cx n α, dAlg_cx h⟩

theorem reC_component_closed {z : FormAlg I M ℂ} (hz : dAlg z = 0) (n : ℕ) :
    SmoothForm.mapCoeff reC (z n) ∈ closedForms I M n := by
  have h0 : (dAlg z) (n + 1) = 0 := by rw [hz, DirectSum.zero_apply]
  exact (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr
    ((SmoothForm.mextDerivₗ_mapCoeff reC (z n)).trans
      ((congrArg (SmoothForm.mapCoeff reC) ((dAlg_apply_succ z n).symm.trans h0)).trans
        (LinearMap.map_zero (SmoothForm.mapCoeff (I := I) (M := M) (k := n + 1) reC))))

theorem cx_reC_component {z : FormAlg I M ℂ} (hz : conjAlg z = z) (n : ℕ) :
    cx n (SmoothForm.mapCoeff reC (z n)) = hom n (z n) := by
  have h := conjAlg_apply z n
  rw [hz] at h
  exact congrArg (hom n) (mapCoeff_cxC_reC _ h.symm)

/-! ### Classes of real parts -/

section Range
variable [FiniteDimensional ℝ E]

/-- The total de Rham class of the real part of an element of the complex scalar form ring. -/
def reCl (z : FormAlg I M ℂ) : deRhamAlgebra I M :=
  ∑ n ∈ Finset.range (finrank ℝ E + 1),
    DirectSum.of (deRhamCohomology I M) n (closedClass (SmoothForm.mapCoeff reC (z n)))

omit [FiniteDimensional ℝ E] in
theorem of_closedClass_reC_zero (n : ℕ) :
    DirectSum.of (deRhamCohomology I M) n
      (closedClass (SmoothForm.mapCoeff reC (0 : SmoothForm I M (ℂ →L[ℂ] ℂ) n))) = 0 := by
  rw [LinearMap.map_zero (SmoothForm.mapCoeff (I := I) (M := M) (k := n) reC), closedClass_zero,
    map_zero]

omit [FiniteDimensional ℝ E] in
theorem closedClass_reC_add {n : ℕ} (φ ψ : SmoothForm I M (ℂ →L[ℂ] ℂ) n)
    (hφ : SmoothForm.mapCoeff reC φ ∈ closedForms I M n)
    (hψ : SmoothForm.mapCoeff reC ψ ∈ closedForms I M n) :
    closedClass (SmoothForm.mapCoeff reC (φ + ψ)) =
      closedClass (SmoothForm.mapCoeff reC φ) + closedClass (SmoothForm.mapCoeff reC ψ) := by
  rw [LinearMap.map_add (SmoothForm.mapCoeff (I := I) (M := M) (k := n) reC),
    closedClass_add hφ hψ]

omit [FiniteDimensional ℝ E] in
theorem reCl_zero : reCl (0 : FormAlg I M ℂ) = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [DirectSum.zero_apply]
  exact of_closedClass_reC_zero n

theorem reCl_cx {n : ℕ} {α : SmoothForm I M ℝ n} (_h : α ∈ closedForms I M n) :
    reCl (cx n α) = DirectSum.of (deRhamCohomology I M) n (closedClass α) := by
  rw [reCl]
  refine (Finset.sum_eq_single n (fun k _ hk => ?_) (fun hn => ?_)).trans ?_
  · rw [cx_apply_of_ne hk]
    exact of_closedClass_reC_zero k
  · rw [closedClass_eq_zero_of_lt _ (by rw [Finset.mem_range] at hn; omega), map_zero]
  · rw [cx_apply_same, mapCoeff_reC_cxC]

omit [FiniteDimensional ℝ E] in
theorem reCl_add {a b : FormAlg I M ℂ} (ha : a ∈ realClosed) (hb : b ∈ realClosed) :
    reCl (a + b) = reCl a + reCl b := by
  rw [reCl, reCl, reCl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [DirectSum.add_apply]
  exact (congrArg _ (closedClass_reC_add _ _ (reC_component_closed ha.2 n)
    (reC_component_closed hb.2 n))).trans (map_add _ _ _)

omit [FiniteDimensional ℝ E] in
theorem reCl_sum {ι : Type*} (t : Finset ι) (f : ι → FormAlg I M ℂ)
    (h : ∀ i ∈ t, f i ∈ realClosed) : reCl (∑ i ∈ t, f i) = ∑ i ∈ t, reCl (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, reCl_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      reCl_add (h i (Finset.mem_insert_self i t))
        (Subring.sum_mem _ fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem reCl_sum_cx (t : Finset ℕ) (α : (n : ℕ) → SmoothForm I M ℝ n)
    (h : ∀ n ∈ t, α n ∈ closedForms I M n) :
    reCl (∑ n ∈ t, cx n (α n)) =
      ∑ n ∈ t, DirectSum.of (deRhamCohomology I M) n (closedClass (α n)) := by
  rw [reCl_sum t _ fun n hn => cx_mem_realClosed (h n hn)]
  exact Finset.sum_congr rfl fun n hn => reCl_cx (h n hn)

/-- A real closed element is the sum of its real homogeneous components. -/
theorem eq_sum_cx_of_mem_realClosed {z : FormAlg I M ℂ} (hz : z ∈ realClosed) :
    z = ∑ n ∈ Finset.range (finrank ℝ E + 1), cx n (SmoothForm.mapCoeff reC (z n)) := by
  classical
  have h1 : z = ∑ k ∈ z.support, DirectSum.of (EndForms I M ℂ) k (z k) :=
    (DirectSum.sum_support_of z).symm
  have h2 : ∑ k ∈ z.support, DirectSum.of (EndForms I M ℂ) k (z k) =
      ∑ k ∈ Finset.range (finrank ℝ E + 1), DirectSum.of (EndForms I M ℂ) k (z k) := by
    refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
    · rw [Finset.mem_range]
      by_contra hlt
      exact (DFinsupp.mem_support_iff.mp hk)
        (SmoothForm.eq_zero_of_finrank_lt (I := I) (M := M) (F := ℂ →L[ℂ] ℂ) (k := k)
          (by omega) (z k))
    · rw [DFinsupp.notMem_support_iff.mp hk, map_zero]
  refine h1.trans (h2.trans (Finset.sum_congr rfl fun n _ => ?_))
  exact (cx_reC_component hz.1 n).symm

omit [FiniteDimensional ℝ E] in
theorem of_closedClass_mul {i j : ℕ} {α : SmoothForm I M ℝ i} {β : SmoothForm I M ℝ j}
    (hα : α ∈ closedForms I M i) (hβ : β ∈ closedForms I M j) :
    DirectSum.of (deRhamCohomology I M) i (closedClass α) *
        DirectSum.of (deRhamCohomology I M) j (closedClass β) =
      DirectSum.of (deRhamCohomology I M) (i + j) (closedClass (SmoothForm.wedge α β)) := by
  rw [DirectSum.of_mul_of, closedClass_of_mem hα, closedClass_of_mem hβ,
    closedClass_of_mem (SmoothForm.wedge_mem_closedForms hα hβ)]
  exact congrArg _ (deRhamCohomology.wedge_mk ⟨α, hα⟩ ⟨β, hβ⟩)

theorem reCl_mul {a b : FormAlg I M ℂ} (ha : a ∈ realClosed) (hb : b ∈ realClosed) :
    reCl (a * b) = reCl a * reCl b := by
  have hα := fun i => reC_component_closed ha.2 i
  have hβ := fun j => reC_component_closed hb.2 j
  have hab : a * b = ∑ i ∈ Finset.range (finrank ℝ E + 1),
      ∑ j ∈ Finset.range (finrank ℝ E + 1),
        cx (i + j) (SmoothForm.wedge (SmoothForm.mapCoeff reC (a i))
          (SmoothForm.mapCoeff reC (b j))) :=
    (congrArg₂ (· * ·) (eq_sum_cx_of_mem_realClosed ha) (eq_sum_cx_of_mem_realClosed hb)).trans
      ((Finset.sum_mul_sum _ _ _ _).trans
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (cx_wedge _ _).symm))
  have hmem : ∀ i j, cx (i + j) (SmoothForm.wedge (SmoothForm.mapCoeff reC (a i))
      (SmoothForm.mapCoeff reC (b j))) ∈ realClosed (I := I) (M := M) := fun i j =>
    cx_mem_realClosed (SmoothForm.wedge_mem_closedForms (hα i) (hβ j))
  rw [hab, reCl_sum _ _ fun i _ => Subring.sum_mem _ fun j _ => hmem i j]
  refine (Finset.sum_congr rfl fun i _ => (reCl_sum _ _ fun j _ => hmem i j).trans
    (Finset.sum_congr rfl fun j _ => (reCl_cx
      (SmoothForm.wedge_mem_closedForms (hα i) (hβ j))).trans
        (of_closedClass_mul (hα i) (hβ j)).symm)).trans ?_
  exact (Finset.sum_mul_sum _ _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem one_eq_cx : (1 : FormAlg I M ℂ) =
    cx 0 ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M (1 : ℝ))).1 := by
  refine (hom_one (I := I) (M := M) (V := ℂ)).symm.trans (congrArg (hom 0) ?_)
  apply Subtype.ext
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [oneForm_apply, mapCoeff_apply', coe_closedFormsZeroEquiv_symm_apply,
    RoughForm.ofFunction_apply]
  change (1 : ℂ →L[ℂ] ℂ) = cxC 1
  rw [cxC_apply, Complex.ofReal_one, one_smul]

theorem reCl_one : reCl (1 : FormAlg I M ℂ) = 1 := by
  rw [one_eq_cx,
    reCl_cx ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M (1 : ℝ))).2,
    closedClass_of_mem ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M (1 : ℝ))).2]
  change _ = DirectSum.of (deRhamCohomology I M) 0 (deRhamCohomology.const I M 1)
  rw [deRhamCohomology.const_eq_mk]

/-- Taking de Rham classes of real parts, as a ring homomorphism on real closed elements. -/
def reClHom : realClosed (I := I) (M := M) →+* deRhamAlgebra I M where
  toFun z := reCl z.1
  map_one' := reCl_one
  map_mul' a b := reCl_mul a.2 b.2
  map_zero' := reCl_zero
  map_add' a b := reCl_add a.2 b.2

theorem reClHom_apply (z : realClosed (I := I) (M := M)) : reClHom z = reCl z.1 := rfl

theorem reCl_list_prod (l : List (FormAlg I M ℂ)) (h : ∀ z ∈ l, z ∈ realClosed) :
    reCl l.prod = (l.map reCl).prod := by
  induction l with
  | nil => exact reCl_one
  | cons a l ih =>
    have hl : ∀ z ∈ l, z ∈ realClosed (I := I) (M := M) := fun z hz =>
      h z (List.mem_cons_of_mem a hz)
    rw [List.prod_cons, reCl_mul (h a List.mem_cons_self) (Subring.list_prod_mem _ hl), ih hl,
      List.map_cons, List.prod_cons]

end Range

end CartanDetection

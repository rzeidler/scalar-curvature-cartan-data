module
public import CartanDetection.Lib.GradedDifferential
public import CartanDetection.Lib.OddChernClosed
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-! The graded ring of endomorphism-valued smooth forms, with the exterior derivative as a
graded derivation and the trace as a graded trace. Chern–Weil identities are then ring
identities (`GradedDifferential`). -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Endomorphism-valued smooth forms of degree `k`. -/
def EndForms (k : ℕ) : Type _ := SmoothForm I M (V →L[ℂ] V) k

instance (k : ℕ) : AddCommGroup (EndForms I M V k) :=
  inferInstanceAs (AddCommGroup (SmoothForm I M (V →L[ℂ] V) k))

instance (k : ℕ) : Module ℝ (EndForms I M V k) :=
  inferInstanceAs (Module ℝ (SmoothForm I M (V →L[ℂ] V) k))

variable {I M V}

theorem Sim.mk_eq {a b : ℕ} {φ : SmoothForm I M (V →L[ℂ] V) a}
    {ψ : SmoothForm I M (V →L[ℂ] V) b} (h : Sim φ ψ) :
    (GradedMonoid.mk a φ : GradedMonoid (EndForms I M V)) = GradedMonoid.mk b ψ := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

instance gMulEnd : GradedMonoid.GMul (EndForms I M V) where
  mul a b := SmoothForm.wedgeWith (mulR (V := V)) a b

instance gOneEnd : GradedMonoid.GOne (EndForms I M V) where
  one := oneForm

instance gMonoidEnd : GradedMonoid.GMonoid (EndForms I M V) where
  one_mul a := (sim_one_wedge (I := I) (M := M) (V := V) a.2).mk_eq
  mul_one a := (sim_wedge_one (I := I) (M := M) (V := V) a.2).mk_eq
  mul_assoc a b c := (sim_assoc (I := I) (M := M) (mulR (V := V)) mulR mulR mulR mulR_assoc
    a.2 b.2 c.2).mk_eq

instance gRingEnd : DirectSum.GRing (EndForms I M V) where
  toGMonoid := gMonoidEnd
  mul_zero := fun {i j} a ↦ show SmoothForm.wedgeWith (mulR (V := V))
      (a : SmoothForm I M (V →L[ℂ] V) i) (0 : SmoothForm I M (V →L[ℂ] V) j) = 0 from
    LinearMap.map_zero _
  zero_mul := fun {i j} b ↦ show SmoothForm.wedgeWith (mulR (V := V))
      (0 : SmoothForm I M (V →L[ℂ] V) i) (b : SmoothForm I M (V →L[ℂ] V) j) = 0 from
    LinearMap.map_zero₂ _ _
  mul_add := fun {i j} a b c ↦ show SmoothForm.wedgeWith (mulR (V := V))
      (a : SmoothForm I M (V →L[ℂ] V) i) ((b : SmoothForm I M (V →L[ℂ] V) j) + c) = _ from
    LinearMap.map_add _ _ _
  add_mul := fun {i j} a b c ↦ show SmoothForm.wedgeWith (mulR (V := V))
      ((a : SmoothForm I M (V →L[ℂ] V) i) + b) (c : SmoothForm I M (V →L[ℂ] V) j) = _ from
    LinearMap.map_add₂ _ _ _ _
  natCast := fun n ↦ (n : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0)
  natCast_zero := by
    change ((0 : ℕ) : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0) = 0
    rw [Nat.cast_zero, zero_smul]
  natCast_succ := fun n ↦ by
    change ((n + 1 : ℕ) : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0) =
      (n : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0) + oneForm
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rfl
  intCast := fun n ↦ (n : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0)
  intCast_ofNat := fun n ↦ by
    change ((n : ℤ) : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0) = (n : ℝ) • oneForm
    rw [Int.cast_natCast]
  intCast_negSucc_ofNat := fun n ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) • (oneForm : SmoothForm I M (V →L[ℂ] V) 0) =
      -(((n + 1 : ℕ) : ℝ) • oneForm)
    rw [Int.cast_negSucc]
    exact neg_smul (((n + 1 : ℕ) : ℝ)) (oneForm : SmoothForm I M (V →L[ℂ] V) 0)

variable (I M V) in
/-- The total ring of endomorphism-valued forms. -/
abbrev FormAlg := ⨁ k : ℕ, EndForms I M V k

/-- A homogeneous element. -/
abbrev hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) : FormAlg I M V :=
  DirectSum.of (EndForms I M V) k φ

theorem hom_mul_hom {k l : ℕ} (φ : SmoothForm I M (V →L[ℂ] V) k)
    (ψ : SmoothForm I M (V →L[ℂ] V) l) :
    hom k φ * hom l ψ = hom (k + l) (SmoothForm.wedgeWith mulR φ ψ) :=
  DirectSum.of_mul_of _ _

theorem hom_eq_of_sim {a b : ℕ} {φ : SmoothForm I M (V →L[ℂ] V) a}
    {ψ : SmoothForm I M (V →L[ℂ] V) b} (h : Sim φ ψ) : hom a φ = hom b ψ :=
  DirectSum.of_eq_of_gradedMonoid_eq h.mk_eq

theorem hom_one : hom 0 (oneForm : SmoothForm I M (V →L[ℂ] V) 0) = 1 := rfl

/-! ### The exterior derivative, the grading automorphism and the trace -/

/-- The exterior derivative on the total ring. -/
def dAlg : FormAlg I M V →+ FormAlg I M V :=
  DirectSum.toAddMonoid fun k => (DirectSum.of (EndForms I M V) (k + 1)).comp
    (mextDerivₗ I (F := V →L[ℂ] V) k).toAddMonoidHom

theorem dAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    dAlg (hom k φ) = hom (k + 1) (mextDerivₗ I k φ) :=
  DirectSum.toAddMonoid_of _ _ _

theorem eps_mul_aux {i j : ℕ} (a : SmoothForm I M (V →L[ℂ] V) i)
    (b : SmoothForm I M (V →L[ℂ] V) j) :
    hom (i + j) ((-1 : ℝ) ^ (i + j) • SmoothForm.wedgeWith (mulR (V := V)) a b) =
      hom i ((-1 : ℝ) ^ i • a) * hom j ((-1 : ℝ) ^ j • b) := by
  rw [hom_mul_hom, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul, pow_add]

/-- The grading automorphism: `(-1)^k` in degree `k`. -/
def epsAlg : FormAlg I M V →+* FormAlg I M V :=
  DirectSum.toSemiring
    (fun k => (DirectSum.of (EndForms I M V) k).comp
      (⟨⟨fun φ => (-1 : ℝ) ^ k • φ, smul_zero _⟩, smul_add _⟩ :
        EndForms I M V k →+ EndForms I M V k))
    (by
      change hom 0 ((-1 : ℝ) ^ 0 • (oneForm : SmoothForm I M (V →L[ℂ] V) 0)) = 1
      rw [pow_zero, one_smul]
      rfl)
    (fun a b => eps_mul_aux a b)

theorem epsAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    epsAlg (hom k φ) = hom k ((-1 : ℝ) ^ k • φ) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem hom_add (k : ℕ) (φ ψ : SmoothForm I M (V →L[ℂ] V) k) :
    hom k (φ + ψ) = hom k φ + hom k ψ := map_add (DirectSum.of (EndForms I M V) k) φ ψ

theorem hom_neg (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    hom k (-φ) = -hom k φ := map_neg (DirectSum.of (EndForms I M V) k) φ

theorem hom_zero (k : ℕ) : hom k (0 : SmoothForm I M (V →L[ℂ] V) k) = 0 :=
  map_zero (DirectSum.of (EndForms I M V) k)

theorem hom_cast {a b : ℕ} (h : a = b) (φ : SmoothForm I M (V →L[ℂ] V) a) :
    hom b (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M (V →L[ℂ] V) q) h φ) =
      hom a φ :=
  (hom_eq_of_sim (Sim.cast h φ)).symm

theorem leibniz_hom {k l : ℕ} (φ : SmoothForm I M (V →L[ℂ] V) k)
    (ψ : SmoothForm I M (V →L[ℂ] V) l) :
    dAlg (hom k φ * hom l ψ) =
      dAlg (hom k φ) * hom l ψ + epsAlg (hom k φ) * dAlg (hom l ψ) := by
  rw [hom_mul_hom, dAlg_hom, dAlg_hom, dAlg_hom, epsAlg_hom, hom_mul_hom, hom_mul_hom,
    SmoothForm.mextDerivₗ_wedgeWith, hom_add, hom_cast, LinearMap.map_smul₂,
    ← LinearEquiv.map_smul, hom_cast]

theorem dAlg_leibniz (a b : FormAlg I M V) :
    dAlg (a * b) = dAlg a * b + epsAlg a * dAlg b := by
  induction a using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, map_add, add_mul, add_mul]; abel
  | of k φ =>
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero, add_zero]
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add, mul_add]; abel
    | of l ψ => exact leibniz_hom φ ψ

theorem eps_eps_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    epsAlg (epsAlg (hom k φ)) = hom k φ := by
  rw [epsAlg_hom, epsAlg_hom, smul_smul, ← mul_pow]
  norm_num

theorem d_d_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) : dAlg (dAlg (hom k φ)) = 0 := by
  rw [dAlg_hom, dAlg_hom, show mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 from
    DFunLike.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := V →L[ℂ] V) k) φ, hom_zero]

theorem d_eps_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    dAlg (epsAlg (hom k φ)) = -epsAlg (dAlg (hom k φ)) := by
  rw [epsAlg_hom, dAlg_hom, dAlg_hom, epsAlg_hom, LinearMap.map_smul, pow_succ, mul_neg_one,
    show (-(-1 : ℝ) ^ k) • mextDerivₗ I k φ = -((-1 : ℝ) ^ k • mextDerivₗ I k φ) from by
      first | module | exact neg_smul ((-1 : ℝ) ^ k) (mextDerivₗ I k φ), hom_neg, neg_neg]

theorem isGradedDerivation :
    GradedDifferential.IsGradedDerivation (epsAlg (I := I) (M := M) (V := V)) dAlg where
  invol a := by
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of k φ => exact eps_eps_hom k φ
  leibniz := dAlg_leibniz
  sq a := by
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | of k φ => exact d_d_hom k φ
  anti a := by
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
    | of k φ => exact d_eps_hom k φ

/-! ### The trace -/

/-- The complex trace as a real-linear map. -/
def trC : (V →L[ℂ] V) →L[ℝ] ℂ :=
  ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap.restrictScalars ℝ

theorem trC_apply (a : V →L[ℂ] V) : trC a = LinearMap.trace ℂ V a.toLinearMap := rfl

theorem trC_mul_comm (a b : V →L[ℂ] V) : trC (a * b) = trC (b * a) :=
  LinearMap.trace_mul_comm ℂ a.toLinearMap b.toLinearMap

variable (I M) in
/-- The graded group of complex-valued smooth forms. -/
abbrev ScalarForms := ⨁ k : ℕ, SmoothForm I M ℂ k

/-- The trace on the total ring. -/
def trAlg : FormAlg I M V →+ ScalarForms I M :=
  DirectSum.toAddMonoid fun k => (DirectSum.of (fun k => SmoothForm I M ℂ k) k).comp
    (SmoothForm.mapCoeff (I := I) (M := M) (k := k) (trC (V := V))).toAddMonoidHom

theorem trAlg_hom (k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) k) :
    trAlg (hom k φ) = DirectSum.of (fun k => SmoothForm I M ℂ k) k (SmoothForm.mapCoeff trC φ) :=
  DirectSum.toAddMonoid_of _ _ _

theorem Sim.gmk_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℕ}
    {φ : SmoothForm I M F a} {ψ : SmoothForm I M F b} (h : Sim φ ψ) :
    (GradedMonoid.mk a φ : GradedMonoid fun k => SmoothForm I M F k) = GradedMonoid.mk b ψ := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem tr_comm_hom {k l : ℕ} (hk : Even k) (φ : SmoothForm I M (V →L[ℂ] V) k)
    (ψ : SmoothForm I M (V →L[ℂ] V) l) :
    trAlg (hom k φ * hom l ψ) = trAlg (hom l ψ * hom k φ) := by
  let ν : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) →L[ℝ] ℂ :=
    (ContinuousLinearMap.postcomp (V →L[ℂ] V) (trC (V := V))).comp mulR
  have hν : ∀ a b, ν a b = ν b a := fun a b => trC_mul_comm a b
  rw [hom_mul_hom, hom_mul_hom, trAlg_hom, trAlg_hom,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp, SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sim.gmk_eq (Sim.of_apply (Nat.add_comm k l) ?_))
  intro x v
  have h := SmoothForm.wedgeWith_comm ν hν ψ φ x v
  rw [(hk.mul_left l).neg_one_pow, one_smul] at h
  exact h

theorem tr_comm_hom_left {k : ℕ} (hk : Even k) (φ : SmoothForm I M (V →L[ℂ] V) k)
    (b : FormAlg I M V) : trAlg (hom k φ * b) = trAlg (b * hom k φ) := by
  induction b using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add b b' hb hb' => rw [mul_add, add_mul, map_add, map_add, hb, hb']
  | of l ψ => exact tr_comm_hom hk φ ψ

theorem eps_apply_hom (j k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) j) :
    (epsAlg (hom j φ)) k = (-1 : ℝ) ^ k • (hom j φ) k := by
  classical
  rw [epsAlg_hom]
  by_cases h : j = k
  · subst h
    exact (DirectSum.of_eq_same (β := EndForms I M V) j _).trans
      (congrArg _ (DirectSum.of_eq_same (β := EndForms I M V) j φ).symm)
  · have h' : k ≠ j := fun e => h e.symm
    exact (DirectSum.of_eq_of_ne (β := EndForms I M V) j k _ h').trans (by
      rw [show (hom j φ) k = 0 from DirectSum.of_eq_of_ne (β := EndForms I M V) j k φ h',
        smul_zero])

theorem eps_apply (a : FormAlg I M V) (k : ℕ) : (epsAlg a) k = (-1 : ℝ) ^ k • a k := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, smul_zero]
  | add a b ha hb => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, smul_add]
  | of j φ => exact eps_apply_hom j k φ

/-- The trace is a graded trace: it is cyclic against even elements. -/
theorem tr_comm (a b : FormAlg I M V) (ha : epsAlg a = a) : trAlg (a * b) = trAlg (b * a) := by
  classical
  have hodd (k : ℕ) (hk : Odd k) : a k = 0 := by
    have h := eps_apply a k
    rw [ha, hk.neg_one_pow] at h
    have h2 : (2 : ℝ) • a k = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      module
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have ha' : a = ∑ k ∈ a.support, DirectSum.of (EndForms I M V) k (a k) :=
    (DirectSum.sum_support_of a).symm
  rw [ha', Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with hk | hk
  · exact tr_comm_hom_left hk (a k) b
  · rw [hodd k hk, map_zero, zero_mul, mul_zero]

/-! ### Odd elements -/

theorem tr_anticomm_hom {k l : ℕ} (hk : Odd k) (hl : Odd l)
    (φ : SmoothForm I M (V →L[ℂ] V) k) (ψ : SmoothForm I M (V →L[ℂ] V) l) :
    trAlg (hom k φ * hom l ψ) = -trAlg (hom l ψ * hom k φ) := by
  let ν : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) →L[ℝ] ℂ :=
    (ContinuousLinearMap.postcomp (V →L[ℂ] V) (trC (V := V))).comp mulR
  have hν : ∀ a b, ν a b = ν b a := fun a b => trC_mul_comm a b
  rw [hom_mul_hom, hom_mul_hom, trAlg_hom, trAlg_hom,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp, SmoothForm.mapCoeff_wedgeWith_eq_postcomp,
    ← map_neg]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sim.gmk_eq (Sim.of_apply (Nat.add_comm k l) ?_))
  intro x v
  have h := SmoothForm.wedgeWith_comm ν hν ψ φ x v
  rw [(hl.mul hk).neg_one_pow, neg_one_smul] at h
  change -((SmoothForm.wedgeWith ν ψ φ).1 x v) = _
  rw [h, neg_neg]

theorem component_eq_zero_of_odd (a : FormAlg I M V) (ha : epsAlg a = -a) (k : ℕ)
    (hk : Even k) : a k = 0 := by
  have h := eps_apply a k
  rw [ha, hk.neg_one_pow, one_smul] at h
  have h1 : -(a k) = a k := h
  have h2 : (2 : ℝ) • a k = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem tr_anticomm_hom_left {k : ℕ} (hk : Odd k) (φ : SmoothForm I M (V →L[ℂ] V) k)
    (b : FormAlg I M V) (hb : epsAlg b = -b) :
    trAlg (hom k φ * b) + trAlg (b * hom k φ) = 0 := by
  classical
  have hb' : b = ∑ l ∈ b.support, DirectSum.of (EndForms I M V) l (b l) :=
    (DirectSum.sum_support_of b).symm
  rw [hb', Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases Nat.even_or_odd l with hl | hl
  · rw [component_eq_zero_of_odd b hb l hl, map_zero, mul_zero, zero_mul, map_zero, add_zero]
  · rw [tr_anticomm_hom hk hl φ (b l)]
    exact neg_add_cancel _

/-- The trace anticommutes on odd elements. -/
theorem tr_anticomm (a b : FormAlg I M V) (ha : epsAlg a = -a) (hb : epsAlg b = -b) :
    trAlg (a * b) = -trAlg (b * a) := by
  classical
  refine eq_neg_of_add_eq_zero_left ?_
  have ha' : a = ∑ k ∈ a.support, DirectSum.of (EndForms I M V) k (a k) :=
    (DirectSum.sum_support_of a).symm
  rw [ha', Finset.sum_mul, Finset.mul_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [component_eq_zero_of_odd a ha k hk, map_zero, zero_mul, mul_zero, map_zero, add_zero]
  · exact tr_anticomm_hom_left hk (a k) b hb

theorem formAlg_two_torsion_free (a : FormAlg I M V) (h : a + a = 0) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem scalarForms_two_torsion_free (s : ScalarForms I M) (h : s + s = 0) : s = 0 := by
  have h2 : (2 : ℝ) • s = 0 := by rw [two_smul]; exact h
  calc s = ((2 : ℝ)⁻¹ * 2) • s := by rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • s) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

end CartanDetection

module
public import CartanDetection.Lib.EulerLie
public import CartanDetection.Lib.InvariantClasses
public import CartanDetection.Lib.CoverCharacterFlag
public import CartanDetection.Lib.FlagIdentity
public import CartanDetection.Lib.AssemblyTools
public import CartanDetection.Lib.ProductIntegral
public import CartanDetection.Lib.PermProduct
public import CartanDetection.Lib.TorusFactor
public import CartanDetection.Lib.FlagChern
public import CartanDetection.Lib.TwistedWeylDegree

/-! The Euler constant of `G/T_K → X`: the lowest-degree part of `ch(Δ_K)` on the flag manifold
is the Euler form `∏_{α>0} x_α` of the vertical tangent bundle, and integrating it against the
pullback of a top class of `X` gives a nonzero multiple of the integral over `X`.

* `hiDeg`: the filtration of the form ring by sums of homogeneous elements of high degree.
* `exists_wedge_pairs`: a product of pairs of real one-forms times a real form is a real form,
  nonvanishing along maps carrying a dual frame.
* `exists_flag_top`: the top-degree component of `ch(Δ_K) · π^*V` is nowhere zero for an
  invariant volume form `V` of `X`.
* `exists_orientationFlag`, `exists_euler_const`: the flag manifold is orientable, and the Euler
  constant is nonzero. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Products in the centre of a ring -/

section Center
variable {R S : Type*} [Ring R] [Ring S]

/-- A ring homomorphism maps a product of central elements to the product of central elements
with the same images. -/
theorem map_coe_center_prod (f : R →+* S) {ι : Type*} (s : Finset ι) (a : ι → Subring.center R)
    (b : ι → Subring.center S) (h : ∀ i ∈ s, f (a i : R) = (b i : S)) :
    f ((∏ i ∈ s, a i : Subring.center R) : R) = ((∏ i ∈ s, b i : Subring.center S) : S) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact map_one f
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Subring.coe_mul, Subring.coe_mul, map_mul,
      h i (Finset.mem_insert_self i s), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- Summands annihilating `v` may be dropped from a product of central elements acting on `v`. -/
theorem center_prod_add_mul {ι : Type*} (s : Finset ι) (A Q : ι → Subring.center R) (v : R)
    (h : ∀ i ∈ s, (Q i : R) * v = 0) :
    ((∏ i ∈ s, (A i + Q i) : Subring.center R) : R) * v =
      ((∏ i ∈ s, A i : Subring.center R) : R) * v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    have hc := Subring.mem_center_iff.mp (Q i).2 ((∏ j ∈ s, A j : Subring.center R) : R)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Subring.coe_mul, Subring.coe_mul, mul_assoc,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), Subring.coe_add, add_mul, ← mul_assoc
        (Q i : R), ← hc, mul_assoc _ (Q i : R), h i (Finset.mem_insert_self i s), mul_zero,
      add_zero, mul_assoc]

/-- A product of central elements over a finite type as a list product. -/
theorem coe_center_prod_eq_list {ι : Type*} [Fintype ι] {r : ℕ} (e : Fin r ≃ ι)
    (c : ι → Subring.center R) :
    ((∏ i, c i : Subring.center R) : R) = (List.ofFn fun j => (c (e j) : R)).prod := by
  rw [← Equiv.prod_comp e c, ← List.prod_ofFn]
  refine (map_list_prod (Subring.center R).subtype _).trans ?_
  rw [List.map_ofFn]
  rfl

end Center

section General
universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### The filtration by degree -/

/-- Sums of homogeneous elements of degree at least `d`. -/
def hiDeg (d : ℕ) : AddSubgroup (FormAlg I M V) :=
  AddSubgroup.closure {a | ∃ m, d ≤ m ∧ IsHom m a}

theorem IsHom.mem_hiDeg {m d : ℕ} {a : FormAlg I M V} (ha : IsHom m a) (h : d ≤ m) :
    a ∈ hiDeg (I := I) (M := M) (V := V) d := AddSubgroup.subset_closure ⟨m, h, ha⟩

theorem hiDeg_mono {d e : ℕ} (h : d ≤ e) :
    hiDeg (I := I) (M := M) (V := V) e ≤ hiDeg d :=
  AddSubgroup.closure_mono fun _ ⟨m, hm, ha⟩ => ⟨m, h.trans hm, ha⟩

theorem mul_mem_hiDeg {d e : ℕ} {a b : FormAlg I M V} (ha : a ∈ hiDeg (I := I) (M := M) d)
    (hb : b ∈ hiDeg (I := I) (M := M) e) : a * b ∈ hiDeg (I := I) (M := M) (V := V) (d + e) := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, hx⟩ := hx
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m', hm', hy⟩ := hy
      exact (hx.mul hy).mem_hiDeg (by omega)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem eq_zero_of_mem_hiDeg [FiniteDimensional ℝ E] {d : ℕ} {a : FormAlg I M V}
    (h : finrank ℝ E < d) (ha : a ∈ hiDeg (I := I) (M := M) d) : a = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, hx⟩ := hx
    exact hx.eq_zero (lt_of_lt_of_le h hm)
  | zero => rfl
  | add x x' _ _ hx hx' => rw [hx, hx', add_zero]
  | neg x _ hx => rw [hx, neg_zero]

/-- Products of central elements which agree up to higher order agree up to higher order. -/
theorem prod_sub_prod_mem_hiDeg {ι : Type*} (s : Finset ι)
    (a b : ι → Subring.center (FormAlg I M ℂ))
    (ha : ∀ i ∈ s, (a i : FormAlg I M ℂ) ∈ hiDeg (I := I) (M := M) 2)
    (hb : ∀ i ∈ s, (b i : FormAlg I M ℂ) - a i ∈ hiDeg (I := I) (M := M) 3) :
    ((∏ i ∈ s, a i : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) ∈
        hiDeg (I := I) (M := M) (2 * s.card) ∧
      ((∏ i ∈ s, b i : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) -
        ((∏ i ∈ s, a i : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) ∈
        hiDeg (I := I) (M := M) (2 * s.card + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_empty]
      exact (IsHom.one (I := I) (M := M) (V := ℂ)).mem_hiDeg (by simp)
    · rw [Finset.prod_empty, Finset.prod_empty, sub_self]
      exact zero_mem _
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hai := ha i (Finset.mem_insert_self i s)
    have hbi := hb i (Finset.mem_insert_self i s)
    have hB : ((∏ j ∈ s, b j : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) ∈
        hiDeg (I := I) (M := M) (2 * s.card) := by
      have h := add_mem (hiDeg_mono (Nat.le_succ _) ih2) ih1
      rwa [sub_add_cancel] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Subring.coe_mul, Subring.coe_mul]
    refine ⟨hiDeg_mono (by omega) (mul_mem_hiDeg hai ih1), ?_⟩
    have e : (b i : FormAlg I M ℂ) * ((∏ j ∈ s, b j : Subring.center (FormAlg I M ℂ)) :
          FormAlg I M ℂ) -
        (a i : FormAlg I M ℂ) * ((∏ j ∈ s, a j : Subring.center (FormAlg I M ℂ)) :
          FormAlg I M ℂ) =
        ((b i : FormAlg I M ℂ) - a i) * ((∏ j ∈ s, b j : Subring.center (FormAlg I M ℂ)) :
          FormAlg I M ℂ) +
        (a i : FormAlg I M ℂ) * (((∏ j ∈ s, b j : Subring.center (FormAlg I M ℂ)) :
          FormAlg I M ℂ) - ((∏ j ∈ s, a j : Subring.center (FormAlg I M ℂ)) :
          FormAlg I M ℂ)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [e]
    exact add_mem (hiDeg_mono (by omega) (mul_mem_hiDeg hbi hB))
      (hiDeg_mono (by omega) (mul_mem_hiDeg hai ih2))

theorem IsHom.cst_mul {j : ℕ} {a : FormAlg I M ℂ} (c : ℂ) (ha : IsHom j a) :
    IsHom j (cst I M c * a) := by
  obtain ⟨φ, rfl⟩ := ha
  exact ⟨_, cst_mul_hom c j φ⟩

/-! ### The Chern character up to higher order -/

section Chern
variable [FiniteDimensional ℝ E] {D : Type*} [AddCommGroup D]
variable (F : D →+ FormAlg I M ℂ) (hF : ∀ μ, IsHom 2 (F μ)) (N : ℕ)
  (hN : finrank ℝ E < N * 2)

theorem evenCoefficient_zero : evenCoefficient 0 = 1 := by simp [evenCoefficient]

theorem evenCoefficient_one : evenCoefficient 1 = chernScale := by simp [evenCoefficient]

include hF hN in
/-- `exp(i/2π · F μ) = 1 + i/2π · F μ` up to terms of degree at least three. -/
theorem gCh_sub_mem_hiDeg (μ : D) :
    gCh F N μ - (1 + cst I M chernScale * F μ) ∈ hiDeg (I := I) (M := M) 3 := by
  have h0 : constElt I M (cplxEnd (evenCoefficient 0)) * F μ ^ 0 = 1 := by
    rw [← cst_apply, evenCoefficient_zero, map_one, pow_zero, mul_one]
  have h1 : constElt I M (cplxEnd (evenCoefficient 1)) * F μ ^ 1 = cst I M chernScale * F μ := by
    rw [← cst_apply, evenCoefficient_one, pow_one]
  match N, hN with
  | 0, hN => exact absurd hN (by omega)
  | 1, hN =>
    have hz : F μ = 0 := (hF μ).eq_zero (by omega)
    rw [gCh, Finset.sum_range_one, h0, hz, mul_zero, add_zero, sub_self]
    exact zero_mem _
  | K + 2, _ =>
    rw [gCh, Finset.sum_range_succ', Finset.sum_range_succ', h0, h1]
    have e : ∑ k ∈ Finset.range K, constElt I M (cplxEnd (evenCoefficient (k + 1 + 1))) *
          F μ ^ (k + 1 + 1) + cst I M chernScale * F μ + 1 - (1 + cst I M chernScale * F μ) =
        ∑ k ∈ Finset.range K, constElt I M (cplxEnd (evenCoefficient (k + 1 + 1))) *
          F μ ^ (k + 1 + 1) := by abel
    rw [e]
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    exact (((hF μ).pow (k + 1 + 1)).cst_mul (evenCoefficient (k + 1 + 1))).mem_hiDeg (by omega)

include hF hN in
theorem gCh_sub_gCh_neg_mem_hiDeg {μ α : D} (h : μ + μ = α) :
    gCh F N μ - gCh F N (-μ) - cst I M chernScale * F α ∈ hiDeg (I := I) (M := M) 3 := by
  have h1 := gCh_sub_mem_hiDeg F hF N hN μ
  have h2 := gCh_sub_mem_hiDeg F hF N hN (-μ)
  have e : gCh F N μ - gCh F N (-μ) - cst I M chernScale * F α =
      (gCh F N μ - (1 + cst I M chernScale * F μ)) -
        (gCh F N (-μ) - (1 + cst I M chernScale * F (-μ))) := by
    rw [← h, map_add, map_neg, mul_add, mul_neg]
    abel
  rw [e]
  exact sub_mem h1 h2

attribute [local instance] cenAlgebra

include hF in
theorem gZ_mem_hiDeg (α : D) : cst I M chernScale * F α ∈ hiDeg (I := I) (M := M) 2 :=
  ((hF α).cst_mul chernScale).mem_hiDeg le_rfl

/-- The lowest-degree part of the Chern character of a product of differences
`e^{iμ} - e^{-iμ}` is the product of the forms `i/2π · F_{2μ}`. -/
theorem gChHom_prod_sub_mem_hiDeg {ι : Type*} (s : Finset ι) (μ α : ι → D)
    (h : ∀ i ∈ s, μ i + μ i = α i) :
    ((gChHom F hF N hN (∏ i ∈ s, (AddMonoidAlgebra.single (μ i) (1 : ℂ) -
        AddMonoidAlgebra.single (-μ i) (1 : ℂ))) : Subring.center (FormAlg I M ℂ)) :
        FormAlg I M ℂ) -
      ((∏ i ∈ s, (⟨cst I M chernScale * F (α i), gZ_mem_center F hF (α i)⟩ :
        Subring.center (FormAlg I M ℂ)) : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) ∈
      hiDeg (I := I) (M := M) (2 * s.card + 1) := by
  rw [map_prod]
  refine (prod_sub_prod_mem_hiDeg s _ _ (fun i _ => gZ_mem_hiDeg F hF (α i)) fun i hi => ?_).2
  have e : ((gChHom F hF N hN (AddMonoidAlgebra.single (μ i) (1 : ℂ) -
      AddMonoidAlgebra.single (-μ i) (1 : ℂ)) : Subring.center (FormAlg I M ℂ)) :
      FormAlg I M ℂ) = gCh F N (μ i) - gCh F N (-μ i) := by
    rw [map_sub, AddSubgroupClass.coe_sub, gChHom_single, gChHom_single, map_one, one_mul, one_mul]
  rw [e]
  exact gCh_sub_gCh_neg_mem_hiDeg F hF N hN (h i hi)

/-- Against an element of complementary degree only the lowest-degree part of the Chern
character of a product of differences `e^{iμ} - e^{-iμ}` contributes. -/
theorem gChHom_prod_mul_eq {ι : Type*} (s : Finset ι) (μ α : ι → D)
    (h : ∀ i ∈ s, μ i + μ i = α i) {n : ℕ} (hn : finrank ℝ E < 2 * s.card + 1 + n)
    {W : FormAlg I M ℂ} (hW : W ∈ hiDeg (I := I) (M := M) n) :
    ((gChHom F hF N hN (∏ i ∈ s, (AddMonoidAlgebra.single (μ i) (1 : ℂ) -
        AddMonoidAlgebra.single (-μ i) (1 : ℂ))) : Subring.center (FormAlg I M ℂ)) :
        FormAlg I M ℂ) * W =
      ((∏ i ∈ s, (⟨cst I M chernScale * F (α i), gZ_mem_center F hF (α i)⟩ :
        Subring.center (FormAlg I M ℂ)) : Subring.center (FormAlg I M ℂ)) : FormAlg I M ℂ) * W := by
  have h0 := eq_zero_of_mem_hiDeg hn
    (mul_mem_hiDeg (gChHom_prod_sub_mem_hiDeg F hF N hN s μ α h) hW)
  rw [sub_mul] at h0
  exact sub_eq_zero.mp h0

end Chern

end General

/-! ### Products of pairs of real one-forms -/

section Wedge
universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The kernel of a covector, given as an alternating one-map. -/
def covKer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : F [⋀^Fin 1]→L[ℝ] ℝ) :
    Submodule ℝ F :=
  LinearMap.ker ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm α).toLinearMap

theorem mem_covKer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : F [⋀^Fin 1]→L[ℝ] ℝ) (u : F) : u ∈ covKer α ↔ α (fun _ => u) = 0 := by
  have hf : ((ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm α) u =
      α (fun _ => u) := by
    simp
  rw [← hf]
  exact LinearMap.mem_ker

/-- The wedge of a one-form with a form is nonzero along `A` as soon as the one-form takes the
value one somewhere and the form is nonzero along the restriction of `A` to the kernel of the
one-form. -/
theorem wedge_comp_ne_zero {k : ℕ} (a : SmoothForm I M ℝ 1) (τ : SmoothForm I M ℝ k) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] TangentSpace I x)
    (e : F) (he : a.1 x (fun _ => A e) = 1)
    (hne : (τ.1 x).compContinuousLinearMap
      (A.comp (covKer ((a.1 x).compContinuousLinearMap A)).subtypeL) ≠ 0) :
    ((SmoothForm.wedge a τ).1 x).compContinuousLinearMap A ≠ 0 := by
  have hw : ((SmoothForm.wedge a τ).1 x).compContinuousLinearMap A =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        ((a.1 x).compContinuousLinearMap A) ((τ.1 x).compContinuousLinearMap A) := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]
  rw [hw]
  intro h0
  apply hne
  refine ContinuousAlternatingMap.ext fun w => ?_
  have h2 := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    ((a.1 x).compContinuousLinearMap A)
    ((τ.1 x).compContinuousLinearMap A) e
    (fun i => ((w i : covKer ((a.1 x).compContinuousLinearMap A)) : F))
    (fun i => (covector_const _ _).trans ((mem_covKer _ _).1 (w i).2))
  have hr : ((a.1 x).compContinuousLinearMap A) ![e] = 1 := (covector_const _ e).trans he
  rw [h0, hr, ContinuousLinearMap.mul_apply', one_mul] at h2
  exact h2.symm

/-- The product of `r` pairs of complexified real one-forms with a complexified real `m`-form is
the complexification of a real form, which is nonzero along every map carrying a frame dual to
the one-forms and vectors killed by the one-forms on which the `m`-form is nonzero. -/
theorem exists_wedge_pairs (r : ℕ) (a b : Fin r → SmoothForm I M ℝ 1) {m : ℕ}
    (ψ : SmoothForm I M ℝ m) :
    ∃ k, k = 2 * r + m ∧ ∃ τ : SmoothForm I M ℝ k,
      (List.ofFn fun i => (cx 1 (a i) * cx 1 (b i) : FormAlg I M ℂ)).prod * cx m ψ = cx k τ ∧
      ∀ (x : M) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (A : F →L[ℝ] TangentSpace I x),
        (∃ (e f : Fin r → F) (w : Fin m → F),
          (∀ i j, (a i).1 x (fun _ => A (e j)) = if i = j then 1 else 0) ∧
          (∀ i j, (a i).1 x (fun _ => A (f j)) = 0) ∧
          (∀ i j, (b i).1 x (fun _ => A (e j)) = 0) ∧
          (∀ i j, (b i).1 x (fun _ => A (f j)) = if i = j then 1 else 0) ∧
          (∀ i l, (a i).1 x (fun _ => A (w l)) = 0) ∧
          (∀ i l, (b i).1 x (fun _ => A (w l)) = 0) ∧
          ψ.1 x (fun l => A (w l)) ≠ 0) →
        (τ.1 x).compContinuousLinearMap A ≠ 0 := by
  induction r with
  | zero =>
    refine ⟨m, by omega, ψ, ?_, ?_⟩
    · rw [List.ofFn_zero, List.prod_nil, one_mul]
    · rintro x F _ _ A ⟨e, f, w, -, -, -, -, -, -, hw⟩ h
      exact hw (DFunLike.congr_fun h w)
  | succ r ih =>
    obtain ⟨k, hk, τ, hprod, hne⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    refine ⟨1 + (1 + k), by omega, SmoothForm.wedge (a 0) (SmoothForm.wedge (b 0) τ), ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, mul_assoc, mul_assoc, hprod]
      exact ((congrArg (fun z => cx 1 (a 0) * z) (cx_wedge (b 0) τ).symm).trans
        (cx_wedge (a 0) _).symm)
    · rintro x F _ _ A ⟨e, f, w, haa, hab, hba, hbb, haw, hbw, hw⟩
      -- first step: the kernel of `a 0`
      let N₁ := covKer (((a 0).1 x).compContinuousLinearMap A)
      let A₁ : N₁ →L[ℝ] TangentSpace I x := A.comp N₁.subtypeL
      have mem₁ (u : F) (hu : (a 0).1 x (fun _ => A u) = 0) : u ∈ N₁ := (mem_covKer _ u).2 hu
      refine wedge_comp_ne_zero (a 0) (SmoothForm.wedge (b 0) τ) x A (e 0)
        ((haa 0 0).trans (ite_eq_left rfl)) ?_
      -- second step: the kernel of `b 0`
      let N₂ := covKer (((b 0).1 x).compContinuousLinearMap A₁)
      have mem₂ (u : F) (hu : (a 0).1 x (fun _ => A u) = 0)
          (hu' : (b 0).1 x (fun _ => A u) = 0) : (⟨u, mem₁ u hu⟩ : N₁) ∈ N₂ :=
        (mem_covKer _ _).2 hu'
      refine wedge_comp_ne_zero (b 0) τ x A₁ ⟨f 0, mem₁ _ (hab 0 0)⟩
        ((hbb 0 0).trans (ite_eq_left rfl)) ?_
      have he₁ (j : Fin r) : (a 0).1 x (fun _ => A (e j.succ)) = 0 :=
        (haa 0 j.succ).trans (ite_eq_right (Fin.succ_ne_zero j).symm)
      have hf₁ (j : Fin r) : (b 0).1 x (fun _ => A (f j.succ)) = 0 :=
        (hbb 0 j.succ).trans (ite_eq_right (Fin.succ_ne_zero j).symm)
      refine hne x N₂ (A₁.comp N₂.subtypeL)
        ⟨fun j => ⟨⟨e j.succ, mem₁ _ (he₁ j)⟩, mem₂ _ (he₁ j) (hba 0 j.succ)⟩,
          fun j => ⟨⟨f j.succ, mem₁ _ (hab 0 j.succ)⟩, mem₂ _ (hab 0 j.succ) (hf₁ j)⟩,
          fun l => ⟨⟨w l, mem₁ _ (haw 0 l)⟩, mem₂ _ (haw 0 l) (hbw 0 l)⟩,
          fun i j => ?_, fun i j => hab i.succ j.succ, fun i j => hba i.succ j.succ,
          fun i j => ?_, fun i l => haw i.succ l, fun i l => hbw i.succ l, hw⟩
      · refine (haa i.succ j.succ).trans ?_
        simp only [Fin.succ_inj]
      · refine (hbb i.succ j.succ).trans ?_
        simp only [Fin.succ_inj]

end Wedge

/-! ### Pullbacks and top components -/

section Pull
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

theorem pullAlg_cx (f : M' → M) (hf : ContMDiff I' I ∞ f) (n : ℕ) (φ : SmoothForm I M ℝ n) :
    pullAlg f hf (cx n φ) = cx n (SmoothForm.mpullback f hf φ) :=
  (pullAlg_hom f hf n _).trans (congrArg (hom n) (SmoothForm.mpullback_mapCoeff cxC f hf φ))

/-- If the pullback of `z` is a real multiple of a complexified real form, the pullback of the
real part of the component of `z` is that multiple of the form. -/
theorem mpullback_reC_component (f : M' → M) (hf : ContMDiff I' I ∞ f) {z : FormAlg I M ℂ}
    {k : ℕ} {c : ℝ} {τ : SmoothForm I' M' ℝ k} (h : pullAlg f hf z = c • cx k τ) :
    SmoothForm.mpullback f hf (SmoothForm.mapCoeff reC (z k)) = c • τ := by
  have h1 : (pullAlg f hf z) k = c • SmoothForm.mapCoeff cxC τ :=
    (congrArg (fun y : FormAlg I' M' ℂ => y k) h).trans
      ((DirectSum.smul_apply c (cx k τ) k).trans (congrArg (fun y => c • y) (cx_apply_same k τ)))
  exact (SmoothForm.mpullback_mapCoeff reC f hf (z k)).trans
    ((congrArg (SmoothForm.mapCoeff reC) ((pullAlg_apply f hf z k).symm.trans h1)).trans
      ((LinearMap.map_smul (SmoothForm.mapCoeff (I := I') (M := M') (k := k) reC) c _).trans
        (congrArg (fun y => c • y) (mapCoeff_reC_cxC τ))))

/-- A form whose pullback is a nonzero multiple of a form which is nonzero at `x` is nonzero at
the image of `x`. -/
theorem ne_zero_of_mpullback_eq_smul (f : M' → M) (hf : ContMDiff I' I ∞ f) {k : ℕ}
    {φ : SmoothForm I M ℝ k} {c : ℝ} {τ : SmoothForm I' M' ℝ k}
    (h : SmoothForm.mpullback f hf φ = c • τ) (hc : c ≠ 0) (x : M') (hx : τ.1 x ≠ 0) :
    φ.1 (f x) ≠ 0 := by
  intro h0
  apply hx
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 : (SmoothForm.mpullback f hf φ).1 x v = 0 := by
    rw [SmoothForm.mpullback_apply, h0]
    rfl
  rw [h] at h1
  have h2 : c * τ.1 x v = 0 := h1
  exact (mul_eq_zero.mp h2).resolve_left hc

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The top integral of the class of the real part only sees the top component. -/
theorem topInt_reCl (o : Manifold.Orientation I M (Fin (finrank ℝ E))) (z : FormAlg I M ℂ) :
    topInt o (reCl z) = topInt o (DirectSum.of (deRhamCohomology I M) (finrank ℝ E)
      (closedClass (SmoothForm.mapCoeff reC (z (finrank ℝ E))))) := by
  rw [reCl, map_sum]
  refine Finset.sum_eq_single (finrank ℝ E) (fun n _ hn => topInt_of_ne o hn _) fun h => ?_
  exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

end Pull

/-! ### The constant of a fibration with a fibrewise top form -/

section Constant
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [FiniteDimensional ℝ E'] [BoundarylessManifold I' M'] [T2Space M']
  [CompactSpace M'] [ConnectedSpace M']

/-- If `a · f^*V` has a nowhere vanishing top-degree component for one closed top form `V` of
the target, then integrating `[a] · f^*z` over the source is a nonzero multiple of the integral
of the top class `z` over the target. -/
theorem exists_const_of_top_ne_zero (f : M → M') (hf : ContMDiff I I' ∞ f) {a : FormAlg I M ℂ}
    (ha : a ∈ realClosed) (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    (o' : Manifold.Orientation I' M' (Fin (finrank ℝ E')))
    (V : SmoothForm I' M' ℝ (finrank ℝ E')) (hV : V ∈ closedForms I' M' (finrank ℝ E'))
    (h0 : ∀ x, (SmoothForm.mapCoeff reC
      ((a * pullAlg f hf (cx (finrank ℝ E') V)) (finrank ℝ E))).1 x ≠ 0) :
    ∃ w : ℝ, w ≠ 0 ∧ ∀ z : deRhamAlgebra I' M', (∀ k, k ≠ finrank ℝ E' → z k = 0) →
      topInt o (reCl a * pullback f hf z) = w * topInt o' z := by
  let Λ : deRhamCohomology I' M' (finrank ℝ E') →ₗ[ℝ] ℝ :=
    (topInt o) ∘ₗ (LinearMap.mulLeft ℝ (reCl a)) ∘ₗ (pullback f hf) ∘ₗ
      (DirectSum.lof ℝ ℕ (deRhamCohomology I' M') (finrank ℝ E'))
  have hΛ (y : deRhamCohomology I' M' (finrank ℝ E')) :
      Λ y = topInt o (reCl a * pullback f hf (DirectSum.of _ (finrank ℝ E') y)) := rfl
  obtain ⟨c, hc⟩ := exists_eq_mul_classIntegral o' Λ
  have hWr := pullAlg_mem_realClosed f hf (cx_mem_realClosed hV)
  have hz := Subring.mul_mem _ ha hWr
  have e1 : reCl (a * pullAlg f hf (cx (finrank ℝ E') V)) =
      reCl a * pullback f hf
        (DirectSum.of (deRhamCohomology I' M') (finrank ℝ E') (closedClass V)) :=
    (reCl_mul ha hWr).trans (congrArg (fun t => reCl a * t)
      ((reCl_pullAlg f hf (cx_mem_realClosed hV)).trans (congrArg (pullback f hf) (reCl_cx hV))))
  have h := topInt_of_closedClass_ne_zero o rfl _ (reC_component_closed hz.2 _) h0
  have e2 : Λ (closedClass V) ≠ 0 := fun h' =>
    h ((topInt_reCl o _).symm.trans ((congrArg (topInt o) e1).trans ((hΛ _).symm.trans h')))
  refine ⟨c, fun hc0 => e2 (by rw [hc, hc0, zero_mul]), fun z hz' => ?_⟩
  have hzz : z = DirectSum.of (deRhamCohomology I' M') (finrank ℝ E') (z (finrank ℝ E')) := by
    apply DFinsupp.ext
    intro k
    by_cases hk : k = finrank ℝ E'
    · subst hk
      exact (DirectSum.of_eq_same _ _).symm
    · rw [hz' k hk]
      exact (DirectSum.of_eq_of_ne _ _ _ hk).symm
  exact (congrArg (fun y => topInt o (reCl a * pullback f hf y)) hzz).trans
    ((hΛ _).symm.trans (hc (z (finrank ℝ E'))))

end Constant

/-! ### Square-zero products of one-forms -/

section Square
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem cx_one_anticomm (a b : SmoothForm I M ℝ 1) :
    (cx 1 a * cx 1 b : FormAlg I M ℂ) = -(cx 1 b * cx 1 a) :=
  hom_anticomm_of_commute odd_one odd_one _ _ fun _ _ _ => endC_comm _ _

theorem cx_one_sq (a : SmoothForm I M ℝ 1) : (cx 1 a * cx 1 a : FormAlg I M ℂ) = 0 :=
  formAlg_two_torsion_free _ (by
    nth_rewrite 1 [cx_one_anticomm a a]
    exact neg_add_cancel _)

theorem cx_pair_sq (a b : SmoothForm I M ℝ 1) :
    (cx 1 a * cx 1 b) * (cx 1 a * cx 1 b) = (0 : FormAlg I M ℂ) := by
  have e : (cx 1 a * cx 1 b) * (cx 1 a * cx 1 b) =
      cx 1 a * (cx 1 b * cx 1 a) * (cx 1 b : FormAlg I M ℂ) := by simp only [mul_assoc]
  rw [e, cx_one_anticomm b a, mul_neg, neg_mul, ← mul_assoc, cx_one_sq, zero_mul, zero_mul,
    neg_zero]

theorem pairedWedge_eq_comp {E₁ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : E₁ [⋀^Fin k]→L[ℝ] F₁) (ψ : E₁ [⋀^Fin l]→L[ℝ] F₂) (T : E₁ →L[ℝ] E₁)
    (h1 : φ = φ.compContinuousLinearMap T) (h2 : ψ = ψ.compContinuousLinearMap T) :
    ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ φ ψ =
      (ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ φ ψ).compContinuousLinearMap T := by
  rw [ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, ← h1, ← h2]

end Square

/-! ### The flag manifold -/

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IX" => model X.E
local notation "RG" => FormAlg IG P.group.G ℂ
local notation "RF" => FormAlg IF (Flag P) ℂ
set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

attribute [local instance] centerAlgebra cenAlgebra

/-! #### Dimensions -/

/-- `dim 𝔤 = dim 𝔨 + dim X`. -/
theorem finrank_group_eq :
    finrank ℝ P.group.E = finrank ℝ (sigmaEigenspace P 1) + finrank ℝ X.E := by
  have hker : LinearMap.ker (horizProjₗ P) = sigmaEigenspace P 1 := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h1 : tangentProjection P x = 0 :=
        (horizInclₗ_projₗ P x).symm.trans ((congrArg (horizInclₗ P) h).trans (map_zero _))
      have h2 := sub_tangentProjection_mem P x
      rwa [h1, sub_zero] at h2
    · intro h
      exact horizInclₗ_injective P ((horizInclₗ_projₗ P x).trans
        ((tangentProjection_fixed P x h).trans (map_zero _).symm))
  have hr : LinearMap.range (horizProjₗ P) = ⊤ :=
    LinearMap.range_eq_top.mpr fun v => ⟨horizInclₗ P v, horizProjₗ_inclₗ P v⟩
  have h := LinearMap.finrank_range_add_finrank_ker (horizProjₗ P)
  rw [hr, hker, finrank_top, finrank_horiz] at h
  omega

/-- `dim G/T_K = 2 |Φ⁺| + dim X`. -/
theorem flag_finrank_eq :
    finrank ℝ (FlagManifold.E P) = 2 * Fintype.card Φ + finrank ℝ X.E := by
  have h1 := flagTorus_finrank P
  rw [Module.finrank_prod] at h1
  have h2 := torusModel_finrank P
  have h3 := finrank_fixed_eq P
  have h4 := finrank_group_eq P
  rw [Fintype.card_coe]
  omega

/-! #### Horizontal forms -/

theorem linv_zero' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    linv P.group (0 : P.group.E [⋀^Fin k]→L[ℝ] F) = 0 :=
  Subtype.ext (funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl)

/-- The wedge of `eulerRest` with a horizontal alternating map of degree `dim X` vanishes. -/
theorem eulerRest_wedge_eq_zero (μ : Weight P) {k : ℕ} {γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ}
    (hγ : IsDescending P γ) (hk : finrank ℝ X.E < 2 + k) :
    ContinuousAlternatingMap.pairedWedge (mulR (V := ℂ)) (mulR (V := ℂ)).continuous₂
      (eulerRest P μ) (cxC.compContinuousAlternatingMap γ) = 0 := by
  have h1 : eulerRest P μ = (eulerRest P μ).compContinuousLinearMap (tangentProjection P) :=
    ContinuousAlternatingMap.ext fun a => eulerRest_tangentProjection P μ a
  have h2 : cxC.compContinuousAlternatingMap γ =
      (cxC.compContinuousAlternatingMap γ).compContinuousLinearMap (tangentProjection P) :=
    ContinuousAlternatingMap.ext fun a => congrArg cxC
      (hγ.horizontal a (fun i => tangentProjection P (a i))
        (fun i => sub_tangentProjection_mem P (a i)))
  have h3 := pairedWedge_eq_comp (mulR (V := ℂ)) _ _ (tangentProjection P) h1 h2
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h4 : ContinuousAlternatingMap.pairedWedge (mulR (V := ℂ)) (mulR (V := ℂ)).continuous₂
        (eulerRest P μ) (cxC.compContinuousAlternatingMap γ) v =
      ((ContinuousAlternatingMap.pairedWedge (mulR (V := ℂ)) (mulR (V := ℂ)).continuous₂
        (eulerRest P μ) (cxC.compContinuousAlternatingMap γ)).compContinuousLinearMap
          (horizIncl P)) (fun i => horizProj P (v i)) := DFunLike.congr_fun h3 v
  rw [h4]
  refine AlternatingMap.map_linearDependent
    ((ContinuousAlternatingMap.pairedWedge (mulR (V := ℂ)) (mulR (V := ℂ)).continuous₂
      (eulerRest P μ) (cxC.compContinuousAlternatingMap γ)).compContinuousLinearMap
        (horizIncl P)).toAlternatingMap _ fun hli => ?_
  have h5 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_horiz] at h5
  omega

/-- `eulerRest` multiplied with a horizontal form of degree `dim X` vanishes. -/
theorem eulerRest_mul_eq_zero (μ : Weight P) {k : ℕ} {γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ}
    (hγ : IsDescending P γ) (hk : finrank ℝ X.E < 2 + k) :
    hom 2 (linv P.group (eulerRest P μ)) * cx k (linv P.group γ) = (0 : RG) :=
  (hom_mul_hom _ _).trans ((congrArg (hom (2 + k))
    ((congrArg (fun b => SmoothForm.wedgeWith (mulR (V := ℂ)) (linv P.group (eulerRest P μ)) b)
      (mapCoeff_linv P.group cxC γ)).trans
      ((wedgeWith_linv P.group (mulR (V := ℂ)) (eulerRest P μ) _).trans
        ((congrArg (linv P.group) (eulerRest_wedge_eq_zero P μ hγ hk)).trans
          (linv_zero' P (2 + k)))))).trans (hom_zero (2 + k)))

theorem linv_leftT {k : ℕ} (γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (g : P.group.G)
    (w : Fin k → P.group.E) : (linv P.group γ).1 g (fun l => leftT P g (w l)) = γ w :=
  (linv_apply P.group γ g _).trans (congrArg γ (funext fun l => toIdentity_left P g (w l)))

theorem mpullback_proj_descForm {k : ℕ} (γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ)
    (hγ : IsDescending P γ) :
    SmoothForm.mpullback P.proj P.projSmooth (descForm P γ hγ) = linv P.group γ :=
  Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (mpullback_descended P hγ))

set_option maxHeartbeats 1000000 in
/-- The pullback to `G` of the pullback to the flag manifold of an invariant form. -/
theorem pull_flagToSpace_cx {k : ℕ} (γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hγ : IsDescending P γ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (pullAlg (flagToSpace P) (flagToSpace_smooth P) (cx k (descForm P γ hγ))) =
      cx k (linv P.group γ) :=
  (pullAlg_pullAlg (flagToSpace P) (flagToSpace_smooth P)
    (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) _).trans
    ((pullAlg_congr_fun (funext (flagToSpace_mk P)) _ P.projSmooth _).trans
      ((pullAlg_cx P.proj P.projSmooth k _).trans
        (congrArg (cx k) (mpullback_proj_descForm P γ hγ))))

/-! #### The root frame on `G` -/

variable {P}

namespace RootFrame
variable (R : RootFrame P)

theorem xi_leftT (α : Φ) (g : P.group.G) (u : P.group.E) :
    (R.xi α).1 g (fun _ => leftT P g u) = P.B (R.x α) u := by
  have h : (R.xi α).1 g (fun _ => leftT P g u) =
      P.B (R.x α) (toIdentity P g (leftT P g u)) := rfl
  rw [h, toIdentity_left]

theorem eta_leftT (α : Φ) (g : P.group.G) (u : P.group.E) :
    (R.eta α).1 g (fun _ => leftT P g u) = P.B (R.y α) u := by
  have h : (R.eta α).1 g (fun _ => leftT P g u) =
      P.B (R.y α) (toIdentity P g (leftT P g u)) := rfl
  rw [h, toIdentity_left]

/-- `ξ_β η_β` as a central element. -/
def epsC (β : Φ) : Subring.center RG :=
  ⟨cx 1 (R.xi β) * cx 1 (R.eta β),
    IsHom.mem_center (m := 1) (show IsHom (1 + 1) (cx 1 (R.xi β) * cx 1 (R.eta β)) from
      IsHom.mul ⟨_, rfl⟩ ⟨_, rfl⟩)⟩

theorem epsC_sq (β : Φ) : R.epsC β * R.epsC β = 0 := Subtype.ext (cx_pair_sq _ _)

/-- Real constants as central elements. -/
def realC : ℝ →+* Subring.center RG := (cstCen IG P.group.G).comp Complex.ofRealHom

/-- The coefficient matrix `α(β^♯)/2π`. -/
def coeffMatrix : Matrix Φ Φ ℝ :=
  Matrix.of fun α β => (α : Weight P) (weightSharp P β) / (2 * Real.pi)

/-- The contribution of the root planes to `i/2π · F_μ`. -/
def rootC (μ : Weight P) : Subring.center RG :=
  ∑ β : Φ, realC (P := P) (μ (weightSharp P β) / (2 * Real.pi)) * R.epsC β

/-- The horizontal remainder of `i/2π · F_μ`. -/
def restC (μ : Weight P) : Subring.center RG :=
  ⟨hom 2 (linv P.group (eulerRest P μ)), IsHom.mem_center (m := 1) ⟨_, rfl⟩⟩

theorem coe_rootC (μ : Weight P) :
    ((R.rootC μ : Subring.center RG) : RG) =
      ∑ β : Φ, cst IG P.group.G (((μ (weightSharp P β) / (2 * Real.pi) : ℝ) : ℂ)) *
        (cx 1 (R.xi β) * cx 1 (R.eta β)) :=
  (coe_center_sum Finset.univ _).trans (Finset.sum_congr rfl fun _ _ => rfl)

set_option maxHeartbeats 1000000 in
theorem pull_zc (μ : Weight P) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (cst IF (Flag P) chernScale * weightCurvFHom P μ) =
      ((R.rootC μ + restC (P := P) μ : Subring.center RG) : RG) :=
  ((map_mul (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
    (congrArg₂ (fun a b => a * b) (pull_cst P chernScale) (pull_weightCurvFHom P μ))).trans
    ((R.zW_decomp μ).trans
      (congrArg (fun a => a + hom 2 (linv P.group (eulerRest P μ))) (R.coe_rootC μ).symm))

theorem coeffMatrix_permanent_pos [DecidableEq Φ] : 0 < (coeffMatrix (P := P)).permanent := by
  have e : coeffMatrix (P := P) = (2 * Real.pi)⁻¹ •
      Matrix.of fun (α β : Φ) => (α : Weight P) (weightSharp P β) := by
    ext α β
    simp [coeffMatrix, div_eq_inv_mul]
  rw [e, Matrix.permanent_smul]
  exact mul_pos (pow_pos (inv_pos.mpr (by positivity)) _) (permanent_positiveRoots_pos P)

theorem prod_rootC [DecidableEq Φ] :
    (∏ α ∈ Φ, R.rootC α : Subring.center RG) =
      realC (P := P) (coeffMatrix (P := P)).permanent * ∏ β : Φ, R.epsC β :=
  (Finset.prod_coe_sort Φ R.rootC).symm.trans
    (prod_sum_map_mul_eq_permanent (realC (P := P)) R.epsC R.epsC_sq (coeffMatrix (P := P)))

end RootFrame

variable (P)

/-- `i/2π · F_μ` on the flag manifold as a central element. -/
def zcF (μ : Weight P) : Subring.center RF :=
  ⟨cst IF (Flag P) chernScale * weightCurvFHom P μ,
    gZ_mem_center (weightCurvFHom P) (weightCurvFHom_isHom P) μ⟩

/-- The Euler form of the vertical tangent bundle of `G/T_K → X`. -/
def eulerF : RF := ((∏ α ∈ Φ, zcF P α : Subring.center RF) : RF)

/-! #### An invariant volume form of `X` -/

theorem unitAlt_ne_zero' : unitAlt P ≠ 0 := fun h =>
  one_ne_zero (α := ℝ) (DFunLike.congr_fun h Fin.elim0)

theorem descended_zero (k : ℕ) : descended P (0 : P.group.E [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
  (congrArg (descended P) (zero_smul ℝ (0 : P.group.E [⋀^Fin k]→L[ℝ] ℝ)).symm).trans
    ((descended_smul P 0 (IsDescending.zero P)).trans (zero_smul ℝ _))

/-- There is a nonzero descending alternating map of top degree. -/
theorem exists_descending_top :
    ∃ γ : P.group.E [⋀^Fin (finrank ℝ X.E)]→L[ℝ] ℝ, IsDescending P γ ∧ γ ≠ 0 := by
  obtain ⟨j, γ, hγ, hj, hne⟩ :=
    exists_dual_descending P (unitAlt_descending P) (unitAlt_ne_zero' P)
  obtain rfl : j = finrank ℝ X.E := by omega
  refine ⟨γ, hγ, fun h0 => ?_⟩
  subst h0
  refine hne (P.proj 1) ?_
  have hB : (⟨descended P 0, (descended_smooth P hγ).mem_smoothBundleForms⟩ :
      SmoothForm IX X.M ℝ (finrank ℝ X.E)) = 0 := Subtype.ext (descended_zero P _)
  rw [hB, SmoothForm.wedge_def, LinearMap.map_zero]
  rfl

/-! #### The lowest-degree part of `ch(Δ_K)` -/

set_option maxHeartbeats 2000000 in
/-- Against a form of degree `dim X` only the Euler form contributes to `ch(Δ_K)`. -/
theorem chF_weylElt_mul_eq {n : ℕ}
    (hn : finrank ℝ (FlagManifold.E P) < 2 * (Φ).card + 1 + n) {W : RF}
    (hW : W ∈ hiDeg (I := IF) (M := Flag P) n) :
    ((chF P (weylElt P) : Subring.center RF) : RF) * W = eulerF P * W :=
  gChHom_prod_mul_eq (weightCurvFHom P) (weightCurvFHom_isHom P) (degreeBound P)
    (flag_degreeBound_lt P) Φ (fun α => (1 / 2 : ℝ) • α) (fun α => α)
    (fun α _ => by rw [← add_smul]; norm_num) hn hW

set_option maxHeartbeats 2000000 in
/-- The pullback to `G` of the Euler form times an invariant form of degree `dim X`: the
permanent of the Gram matrix of the positive roots times the product of the dual one-forms of the
root vectors and the invariant form. -/
theorem pull_eulerF_mul [DecidableEq Φ] (R : RootFrame P) {k : ℕ}
    (γ : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hγ : IsDescending P γ) (hk : finrank ℝ X.E < 2 + k)
    {r : ℕ} (e : Fin r ≃ Φ) :
    pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (eulerF P * pullAlg (flagToSpace P) (flagToSpace_smooth P) (cx k (descForm P γ hγ))) =
      (RootFrame.coeffMatrix (P := P)).permanent •
        ((List.ofFn fun j : Fin r => (cx 1 (R.xi (e j)) * cx 1 (R.eta (e j)) : RG)).prod *
          cx k (linv P.group γ)) :=
  ((map_mul (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) _ _).trans
    (congrArg₂ (fun a b => a * b)
      (map_coe_center_prod (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) Φ
        (zcF P) (fun μ => R.rootC μ + RootFrame.restC (P := P) μ) (fun μ _ => R.pull_zc μ))
      (pull_flagToSpace_cx P γ hγ))).trans
    ((center_prod_add_mul Φ R.rootC (RootFrame.restC (P := P)) (cx k (linv P.group γ))
      (fun μ _ => eulerRest_mul_eq_zero P μ hγ hk)).trans
      ((congrArg (fun c : Subring.center RG => (c : RG) * cx k (linv P.group γ))
        R.prod_rootC).trans
        ((mul_assoc (cst IG P.group.G (((RootFrame.coeffMatrix (P := P)).permanent : ℝ) : ℂ))
          ((∏ β : Φ, R.epsC β : Subring.center RG) : RG) (cx k (linv P.group γ))).trans
          ((cst_real_mul _ _).trans
            (congrArg (fun z : RG => (RootFrame.coeffMatrix (P := P)).permanent •
              (z * cx k (linv P.group γ))) (coe_center_prod_eq_list e R.epsC))))))

set_option maxHeartbeats 4000000 in
/-- The pullback to `G` of the real part of the top-degree component of `ch(Δ_K) · π^*V`. -/
theorem mpullback_flag_top (R : RootFrame P)
    (γ : P.group.E [⋀^Fin (finrank ℝ X.E)]→L[ℝ] ℝ) (hγ : IsDescending P γ)
    (e : Fin (Fintype.card Φ) ≃ Φ) {k : ℕ} (τ : SmoothForm IG P.group.G ℝ k)
    (hprod : (List.ofFn fun j => (cx 1 (R.xi (e j)) * cx 1 (R.eta (e j)) : RG)).prod *
      cx (finrank ℝ X.E) (linv P.group γ) = cx k τ) :
    ∃ c : ℝ, c ≠ 0 ∧
      SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (SmoothForm.mapCoeff reC ((((chF P (weylElt P) : Subring.center RF) : RF) *
          pullAlg (flagToSpace P) (flagToSpace_smooth P)
            (cx (finrank ℝ X.E) (descForm P γ hγ))) k)) = c • τ := by
  classical
  have hdim := flag_finrank_eq P
  have hW : pullAlg (flagToSpace P) (flagToSpace_smooth P)
      (cx (finrank ℝ X.E) (descForm P γ hγ)) ∈
      hiDeg (I := IF) (M := Flag P) (finrank ℝ X.E) :=
    (IsHom.pullAlg (flagToSpace P) (flagToSpace_smooth P) (IsHom.hom _)).mem_hiDeg le_rfl
  have hn : finrank ℝ (FlagManifold.E P) < 2 * (Φ).card + 1 + finrank ℝ X.E := by
    rw [hdim, Fintype.card_coe]
    omega
  have h1 := chF_weylElt_mul_eq P hn hW
  have h2 := pull_eulerF_mul P R γ hγ (by omega) e
  exact ⟨_, (RootFrame.coeffMatrix_permanent_pos (P := P)).ne',
    mpullback_reC_component (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
      ((congrArg (pullAlg (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)) h1).trans
        (h2.trans (congrArg (fun z : RG => (RootFrame.coeffMatrix (P := P)).permanent • z)
          hprod)))⟩

/-- The product of the dual one-forms of a root frame with a nonzero horizontal form is nowhere
zero. -/
theorem rootFrame_wedge_ne_zero (R : RootFrame P) {m : ℕ}
    (γ : P.group.E [⋀^Fin m]→L[ℝ] ℝ) (hγ : IsDescending P γ) (hγ0 : γ ≠ 0)
    {r : ℕ} (e : Fin r ≃ Φ) :
    ∃ k, k = 2 * r + m ∧ ∃ τ : SmoothForm IG P.group.G ℝ k,
      (List.ofFn fun j => (cx 1 (R.xi (e j)) * cx 1 (R.eta (e j)) : RG)).prod *
        cx m (linv P.group γ) = cx k τ ∧ ∀ g, τ.1 g ≠ 0 := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, γ w ≠ 0 := by
    by_contra hc
    exact hγ0 (ContinuousAlternatingMap.ext fun w => not_not.mp fun hw => hc ⟨w, hw⟩)
  obtain ⟨k, hk, τ, hprod, hne⟩ := exists_wedge_pairs r
    (fun j => R.xi (e j)) (fun j => R.eta (e j)) (linv P.group γ)
  refine ⟨k, hk, τ, hprod, fun g h0 => ?_⟩
  refine hne g P.group.E (leftT P g) ⟨fun j => R.x (e j), fun j => R.y (e j),
    fun l => tangentProjection P (w₀ l), fun i j => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i l => ?_, fun i l => ?_, ?_⟩ ?_
  · refine (R.xi_leftT _ g _).trans ?_
    by_cases h : i = j
    · subst h
      exact (R.xx_self _).trans (ite_eq_left rfl).symm
    · exact (R.xx_ne _ _ fun h' => h (e.injective h')).trans (ite_eq_right h).symm
  · exact (R.xi_leftT _ g _).trans (R.xy _ _)
  · exact (R.eta_leftT _ g _).trans ((P.symmB _ _).trans (R.xy _ _))
  · refine (R.eta_leftT _ g _).trans ?_
    by_cases h : i = j
    · subst h
      exact (R.yy_self _).trans (ite_eq_left rfl).symm
    · exact (R.yy_ne _ _ fun h' => h (e.injective h')).trans (ite_eq_right h).symm
  · exact (R.xi_leftT _ g _).trans
      (metric_fixed_tangent P _ _ (R.x_mem _) (tangentProjection_mem P _))
  · exact (R.eta_leftT _ g _).trans
      (metric_fixed_tangent P _ _ (R.y_mem _) (tangentProjection_mem P _))
  · exact fun h => hw₀ ((hγ.horizontal w₀ _ fun i => sub_tangentProjection_mem P (w₀ i)).trans
      ((linv_leftT P γ g _).symm.trans h))
  · rw [h0]
    rfl

/-- The existence of the nowhere vanishing top form, for an abstract family of forms on the flag
manifold with the pullback property of `mpullback_flag_top`. -/
theorem exists_flag_top_aux
    (Z : SmoothForm IX X.M ℝ (finrank ℝ X.E) → ∀ k : ℕ, SmoothForm IF (Flag P) ℝ k)
    (hZ : ∀ (R : RootFrame P) (γ : P.group.E [⋀^Fin (finrank ℝ X.E)]→L[ℝ] ℝ)
      (hγ : IsDescending P γ) (e : Fin (Fintype.card Φ) ≃ Φ) (k : ℕ)
      (τ : SmoothForm IG P.group.G ℝ k),
      (List.ofFn fun j => (cx 1 (R.xi (e j)) * cx 1 (R.eta (e j)) : RG)).prod *
        cx (finrank ℝ X.E) (linv P.group γ) = cx k τ →
      ∃ c : ℝ, c ≠ 0 ∧ SmoothForm.mpullback (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P)
        (Z (descForm P γ hγ) k) = c • τ) :
    ∃ V : SmoothForm IX X.M ℝ (finrank ℝ X.E), V ∈ closedForms IX X.M (finrank ℝ X.E) ∧
      ∀ x : Flag P, (Z V (finrank ℝ (FlagManifold.E P))).1 x ≠ 0 := by
  have hd := exists_descending_top P
  obtain ⟨γ, hγ, hγ0⟩ := hd
  have hR := exists_rootFrame P
  obtain ⟨R⟩ := hR
  have hw := rootFrame_wedge_ne_zero P R γ hγ hγ0 (Fintype.equivFin Φ).symm
  obtain ⟨k, hk, τ, hprod, hne⟩ := hw
  have hk' : k = finrank ℝ (FlagManifold.E P) := hk.trans (flag_finrank_eq P).symm
  subst hk'
  have hz := hZ R γ hγ (Fintype.equivFin Φ).symm _ τ hprod
  obtain ⟨c, hc, h4⟩ := hz
  refine ⟨descForm P γ hγ, descForm_closed P γ hγ, fun x => ?_⟩
  have hx := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := hx
  exact ne_zero_of_mpullback_eq_smul (QuotientGroup.mk : P.group.G → Flag P) (mk_smooth P) h4
    hc g (hne g)

set_option maxHeartbeats 1000000 in
/-- For an invariant volume form `V` of `X` the top-degree component of `ch(Δ_K) · π^*V` on the
flag manifold has nowhere vanishing real part. -/
theorem exists_flag_top :
    ∃ V : SmoothForm IX X.M ℝ (finrank ℝ X.E), V ∈ closedForms IX X.M (finrank ℝ X.E) ∧
      ∀ x : Flag P, (SmoothForm.mapCoeff reC ((((chF P (weylElt P) : Subring.center RF) : RF) *
        pullAlg (flagToSpace P) (flagToSpace_smooth P) (cx (finrank ℝ X.E) V))
          (finrank ℝ (FlagManifold.E P)))).1 x ≠ 0 :=
  exists_flag_top_aux P
    (fun V k => SmoothForm.mapCoeff reC ((((chF P (weylElt P) : Subring.center RF) : RF) *
      pullAlg (flagToSpace P) (flagToSpace_smooth P) (cx (finrank ℝ X.E) V)) k))
    (fun R γ hγ e _ τ hprod => mpullback_flag_top P R γ hγ e τ hprod)

/-! #### Orientability and the Euler constant -/

set_option maxHeartbeats 1000000 in
/-- The flag manifold `G/T_K` is orientable. -/
theorem exists_orientationFlag :
    Nonempty (Manifold.Orientation IF (Flag P) (Fin (finrank ℝ (FlagManifold.E P)))) :=
  (exists_flag_top P).elim fun _ h =>
    (exists_orientation_integral_ne_zero rfl _ h.2).elim fun o _ => ⟨o⟩

set_option maxHeartbeats 1000000 in
/-- **The Euler constant**: integrating `ch(Δ_K)` against the pullback of a top class of `X`
over the flag manifold is a nonzero multiple of the integral over `X`. -/
theorem exists_euler_const
    (oF : Manifold.Orientation IF (Flag P) (Fin (finrank ℝ (FlagManifold.E P))))
    (oX : Manifold.Orientation IX X.M (Fin (finrank ℝ X.E))) :
    ∃ w : ℝ, w ≠ 0 ∧ ∀ z : deRhamAlgebra IX X.M, (∀ k, k ≠ finrank ℝ X.E → z k = 0) →
      topInt oF (reCl ((chF P (weylElt P) : Subring.center RF) : RF) *
        pullback (flagToSpace P) (flagToSpace_smooth P) z) = w * topInt oX z :=
  (exists_flag_top P).elim fun V h =>
    exists_const_of_top_ne_zero (flagToSpace P) (flagToSpace_smooth P)
      (chF_mem_realClosed P (weylElt_mem_realSums P)) oF oX V h.1 h.2

end CartanDetection

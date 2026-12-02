module
public import CartanDetection.Lib.JacobianDescent
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
public import CartanDetection.Lib.TwistedWeylVolume
public import CartanDetection.Lib.SubgroupTangent
public import TauCeti.Geometry.Manifold.Orientation.TopForm

/-! The torus factor `ϑ^1 ⋯ ϑ^s` on `T_K` is the complexification of a real, nowhere vanishing
top form; in particular its integral over `T_K` (for the orientation it defines) is nonzero. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
namespace CartanDetection

/-! ### Products of real one-forms -/

section General
universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem covector_const {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (α : F [⋀^Fin 1]→L[ℝ] ℝ) (u : F) : α ![u] = α (fun _ => u) :=
  congrArg α (funext fun i => Matrix.cons_val_fin_one u ![] i)

/-- The product of the complexifications of `n` real one-forms is the complexification of a real
`n`-form, which is nonzero on every `n`-dimensional subspace carrying a dual frame. -/
theorem exists_wedge_aux (n : ℕ) (a : Fin n → SmoothForm I M ℝ 1) :
    ∃ m, m = n ∧ ∃ τ : SmoothForm I M ℝ m,
      (List.ofFn fun i => (cx 1 (a i) : FormAlg I M ℂ)).prod = cx m τ ∧
      ∀ (x : M) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (A : F →L[ℝ] TangentSpace I x),
        (∃ e : Fin n → F, ∀ i j, (a i).1 x (fun _ => A (e j)) = if i = j then 1 else 0) →
        (τ.1 x).compContinuousLinearMap A ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨0, rfl, ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M (1 : ℝ))).1, ?_, ?_⟩
    · rw [List.ofFn_zero, List.prod_nil]
      exact one_eq_cx
    · intro x F _ _ A _ h
      have h1 := DFunLike.congr_fun h (fun _ => 0)
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_apply] at h1
      exact one_ne_zero h1
  | succ n ih =>
    obtain ⟨m, rfl, τ, hprod, hne⟩ := ih (fun i => a i.succ)
    refine ⟨1 + m, Nat.add_comm 1 m, SmoothForm.wedge (a 0) τ, ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, hprod]
      exact (cx_wedge _ _).symm
    · intro x F _ _ A ⟨e, he⟩
      have hw : ((SmoothForm.wedge (a 0) τ).1 x).compContinuousLinearMap A =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (((a 0).1 x).compContinuousLinearMap A) ((τ.1 x).compContinuousLinearMap A) := by
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]
      rw [hw]
      set α : F [⋀^Fin 1]→L[ℝ] ℝ := ((a 0).1 x).compContinuousLinearMap A with hα
      let f : F →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1)).symm α
      have hf (u : F) : f u = α ![u] := by
        simp [f, Matrix.vec_single_eq_const]
      have hN : ∀ u, u ∈ LinearMap.ker f.toLinearMap ↔ α ![u] = 0 := fun u => by
        rw [← hf]
        exact LinearMap.mem_ker
      have hval (j : Fin (m + 1)) : α ![e j] = if (0 : Fin (m + 1)) = j then 1 else 0 :=
        (covector_const α (e j)).trans (he 0 j)
      have hr : α ![e 0] = 1 := (hval 0).trans (ite_eq_left rfl)
      intro h0
      refine hne x (LinearMap.ker f.toLinearMap)
        (A.comp (LinearMap.ker f.toLinearMap).subtypeL)
        ⟨fun j => ⟨e j.succ, (hN _).2 ((hval j.succ).trans (ite_eq_right (Fin.succ_ne_zero j).symm))⟩,
          fun i j => ?_⟩ ?_
      · refine (he i.succ j.succ).trans ?_
        simp only [Fin.succ_inj]
      · refine ContinuousAlternatingMap.ext fun w => ?_
        have h2 := ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
          (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α
          ((τ.1 x).compContinuousLinearMap A) (e 0) (fun i => ((w i : LinearMap.ker f.toLinearMap) : F))
          (fun i => (hN _).1 (w i).2)
        rw [h0, hr, ContinuousLinearMap.mul_apply', one_mul] at h2
        exact h2.symm

theorem exists_wedge (n : ℕ) (a : Fin n → SmoothForm I M ℝ 1) (k : ℕ) (hk : n = k) :
    ∃ τ : SmoothForm I M ℝ k,
      (List.ofFn fun i => (cx 1 (a i) : FormAlg I M ℂ)).prod = cx k τ ∧
      ∀ (x : M) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (A : F →L[ℝ] TangentSpace I x),
        (∃ e : Fin n → F, ∀ i j, (a i).1 x (fun _ => A (e j)) = if i = j then 1 else 0) →
        (τ.1 x).compContinuousLinearMap A ≠ 0 := by
  subst hk
  obtain ⟨m, hm, τ, h⟩ := exists_wedge_aux n a
  subst hm
  exact ⟨τ, h⟩

/-! ### Integrals of nowhere vanishing top forms -/

end General

theorem signBasis_cases {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (o : _root_.Orientation ℝ V (Fin k)) (b : Module.Basis (Fin k) ℝ V) :
    (o = b.orientation ∧ _root_.Orientation.signBasis o b = 1) ∨
      (o ≠ b.orientation ∧ _root_.Orientation.signBasis o b = -1) := by
  rcases b.orientation_eq_or_eq_neg o with h | h
  · subst h
    exact Or.inl ⟨rfl, _root_.Orientation.signBasis_orientation b⟩
  · subst h
    refine Or.inr ⟨(Module.Ray.ne_neg_self _).symm, ?_⟩
    rw [_root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation]

section ZeroDim
open Set MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/- The following three statements are copied from
`TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim`. -/

theorem integrableTopForm_iff_isCompact_tsupport_zeroDim' (φ : RoughForm I M ℝ 0) :
    IntegrableTopForm φ ↔ IsCompact (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) φ) :=
  ⟨IntegrableTopForm.isCompact, fun hc ↦ (isSmoothForm_zeroDim (n := 0) φ).integrableTopForm hc
    (Module.finBasisOfFinrankEq ℝ E (Module.finrank_zero_iff.mpr inferInstance))⟩

theorem integralTopForm_ofFunction_zeroDim' (o : Manifold.Orientation I M (Fin 0))
    (b : Module.Basis (Fin 0) ℝ E) (g : M → ℝ) (x : M)
    (hs : (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) (RoughForm.ofFunction I g)) ⊆ {x}) :
    integralTopForm o (RoughForm.ofFunction I g) =
      (Orientation.signBasis (o.orientationAt x) b : ℝ) * g x := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨l, rfl⟩ := o.exists_lift
  have hc : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ)
      (RoughForm.ofFunction I g)) :=
    isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) hs
  have hi := (integrableTopForm_iff_isCompact_tsupport_zeroDim' _).2 hc
  rw [integralTopForm_eq_chartIntegral l _ hi x
    (by simpa only [extChartAt_source_zeroDim] using hs), l.chartIntegral_eq_integral _ b x]
  rw [Module.Basis.addHaar_eq_dirac, integral_dirac,
    Subsingleton.elim (0 : E) (extChartAt I x x),
    RoughForm.signedInChartAt_apply_of_mem_source _ b x _ (mem_extChartAt_source x),
    RoughForm.inChartAt_ofFunction]
  dsimp only
  rw [Manifold.Orientation.orientationAt_mk, Manifold.OrientationLift.signBasis_orientationAt,
    (extChartAt I x).left_inv (mem_extChartAt_source x)]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply, Units.val_mul, Int.cast_mul]
  ring

theorem integralTopForm_finite_zeroDim' [Fintype M]
    (o : Manifold.Orientation I M (Fin 0)) (b : Module.Basis (Fin 0) ℝ E) (φ : RoughForm I M ℝ 0) :
    integralTopForm o φ =
      ∑ x : M, (Orientation.signBasis (o.orientationAt x) b : ℝ) * φ x ![] := by
  classical
  conv_lhs => rw [φ.eq_ofFunction]
  have : T1Space M := I.t1Space M
  let g : M → ℝ := fun x => φ x 0
  change integralTopForm o (RoughForm.ofFunction I g) = _
  let δ : M → RoughForm I M ℝ 0 := fun x ↦
    RoughForm.ofFunction I (fun y ↦ if y = x then g x else 0)
  have hs (x : M) : (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) (δ x)) ⊆ {x} := by
    apply closure_minimal _ isClosed_singleton
    intro y hy
    by_contra hn
    have hne : y ≠ x := by simpa only [mem_singleton_iff] using hn
    apply hy
    ext v
    simp [δ, RoughForm.ofFunction_apply, hne]
    rfl
  have hc (x : M) : IsCompact (_root_.tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) (δ x)) :=
    isCompact_singleton.of_isClosed_subset
    (_root_.isClosed_tsupport (α := E [⋀^Fin _]→L[ℝ] ℝ) _) (hs x)
  have hi (x : M) : IntegrableTopForm (δ x) :=
    (integrableTopForm_iff_isCompact_tsupport_zeroDim' _).2 (hc x)
  have he : RoughForm.ofFunction I g = ∑ x : M, δ x := by
    ext y v
    simp [δ, RoughForm.ofFunction_apply, Finset.sum_apply,
      ContinuousAlternatingMap.sum_apply]
  rw [he, integralTopForm_sum o δ Finset.univ (fun x _ ↦ hi x)]
  apply Finset.sum_congr rfl
  intro x _
  have h := integralTopForm_ofFunction_zeroDim' o b
    (fun y ↦ if y = x then g x else 0) x (hs x)
  rw [Subsingleton.elim (![] : Fin 0 → TangentSpace I x) 0]
  simpa only [δ, ite_true] using h

end ZeroDim

section General
universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A manifold modelled on a zero-dimensional space is discrete. -/
theorem discreteTopology_of_subsingleton {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I : ModelWithCorners ℝ E' H') [TopologicalSpace M']
    [ChartedSpace H' M'] [Subsingleton E'] : DiscreteTopology M' := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  have hs : (chartAt H' x).source = {x} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_chart_source H' x, fun y hy => ?_⟩
    have h1 : extChartAt I x y = extChartAt I x x := Subsingleton.elim _ _
    exact (extChartAt I x).injOn (by rwa [extChartAt_source]) (mem_extChartAt_source x) h1
  rw [← hs]
  exact (chartAt H' x).open_source

/-- A nowhere vanishing smooth top form on a nonempty compact manifold has nonzero integral for
the orientation it defines. -/
theorem exists_orientation_integral_ne_zero [CompactSpace M] [Nonempty M] {k : ℕ}
    (hk : finrank ℝ E = k) (τ : SmoothForm I M ℝ k) (h0 : ∀ x, τ.1 x ≠ 0) :
    ∃ o : Manifold.Orientation I M (Fin k), integralTopForm o τ.1 ≠ 0 := by
  have hφ : IsSmoothForm I 0 τ.1 := τ.isSmoothForm.of_le (by simp)
  refine ⟨Manifold.Orientation.ofTopForm hk τ.1 hφ h0, ?_⟩
  obtain rfl | hpos := Nat.eq_zero_or_pos k
  · have : Subsingleton E := Module.finrank_zero_iff.mp hk
    have : DiscreteTopology M := discreteTopology_of_subsingleton I
    have : Finite M := finite_of_compact_of_discrete
    have : Fintype M := Fintype.ofFinite M
    let b : Module.Basis (Fin 0) ℝ E := Module.finBasisOfFinrankEq ℝ E hk
    rw [integralTopForm_finite_zeroDim' _ b]
    refine (Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty).ne'
    have hx : τ.1 x ![] ≠ 0 := fun h => h0 x (ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      exact h)
    have hb : (τ.1 x) (b : Fin 0 → TangentSpace I x) = τ.1 x ![] :=
      congrArg (τ.1 x) (Subsingleton.elim _ _)
    have hiff := Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff hk hφ h0
      (x := x) b
    replace hiff : _ ↔ 0 < τ.1 x ![] :=
      ⟨fun h => (hiff.mp h).trans_eq hb, fun h => hiff.mpr (h.trans_eq hb.symm)⟩
    rcases signBasis_cases ((Manifold.Orientation.ofTopForm hk τ.1 hφ h0).orientationAt x) b
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      simpa using hiff.mp h1.symm
    · rw [h2]
      have : τ.1 x ![] < 0 := lt_of_le_of_ne (not_lt.mp fun hp => h1 (hiff.mpr hp).symm) hx
      simpa using this
  · have : NeZero k := ⟨hpos.ne'⟩
    refine (integralTopForm_pos _ hφ (isClosed_tsupport _).isCompact (fun x c hc =>
      ((Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff hk hφ h0 c).mp hc).le)
      ?_).ne'
    obtain ⟨x⟩ := ‹Nonempty M›
    let b : Module.Basis (Fin k) ℝ (TangentSpace I x) := Module.finBasisOfFinrankEq ℝ E hk
    let c := b.adjustToOrientation
      ((Manifold.Orientation.ofTopForm hk τ.1 hφ h0).orientationAt x)
    have hc : c.orientation = (Manifold.Orientation.ofTopForm hk τ.1 hφ h0).orientationAt x :=
      b.orientation_adjustToOrientation _
    exact ⟨x, c, hc,
      (Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff hk hφ h0 c).mp hc⟩

end General

/-! ### The torus factor -/

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IT" => model (WeylBlock.torusModel P)
local notation "rk" => finrank ℝ (torusLie P)

theorem coordC_eq_cxC (l : Fin rk) (y : P.group.E) : coordC P l y = cxC (torusCoord P l y) := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [coordC_apply, cxC_apply]
  simp

/-- The real coordinate one-forms `ϑ^l` of the Maurer–Cartan form of `T_K`. -/
def thetaR (l : Fin rk) : SmoothForm IT (TK P) ℝ 1 :=
  SmoothForm.mapCoeff (torusCoord P l) (mcTorus P)

theorem XT_eq_cx (l : Fin rk) : XT P l = cx 1 (thetaR P l) := by
  refine congrArg (hom 1) (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
  rw [mapCoeff_apply', mapCoeff_apply']
  exact (coordC_eq_cxC P l _).trans (congrArg cxC (mapCoeff_apply' _ _ x v).symm)

theorem torusModel_finrank : finrank ℝ (WeylBlock.torusModel P) = rk :=
  (finrank_subgroupLie P.group (isotropyTorus P) (WeylBlock.torusData P)).symm

theorem torusCoord_basis (i j : Fin rk) :
    torusCoord P i ((torusBasis P j : torusLie P) : P.group.E) = if i = j then 1 else 0 := by
  change (torusBasis P).coord i ⟨prT P (torusBasis P j : torusLie P), prT_mem P _⟩ = _
  have h : (⟨prT P (torusBasis P j : torusLie P), prT_mem P _⟩ : torusLie P) = torusBasis P j :=
    Subtype.ext (prT_of_mem P _ (torusBasis P j).2)
  rw [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

theorem thetaR_leftExp (l : Fin rk) (t : TK P) (u : WeylBlock.torusModel P) :
    (thetaR P l).1 t (fun _ => leftExp IT (TK P) t u) = torusCoord P l (torusIncl P u) := by
  refine (mapCoeff_apply' _ _ t _).trans (congrArg (torusCoord P l) ?_)
  change torusIncl P (leftLog IT (TK P) t (leftExp IT (TK P) t u)) = _
  rw [leftLog_leftExp]

/-- **The torus factor**: `ϑ^1 ⋯ ϑ^s` is the complexification of a real top form on `T_K` with
nonzero integral. -/
theorem torusVolumeT_integral_ne_zero (C : Construction P) :
    ∃ (o : Manifold.Orientation IT (TK P) (Fin (finrank ℝ (WeylBlock.torusModel P))))
      (τ : SmoothForm IT (TK P) ℝ (finrank ℝ (WeylBlock.torusModel P))),
      torusVolumeT P C = cx _ τ ∧ integralTopForm o τ.1 ≠ 0 := by
  obtain ⟨τ, hprod, hne⟩ := exists_wedge (I := IT) (M := TK P)
    (representativeIndices C.orbitComplement).length
    (fun l => thetaR P (l.cast C.orbitRank)) (finrank ℝ (WeylBlock.torusModel P))
    (C.orbitRank.trans (torusModel_finrank P).symm)
  have h0 : ∀ t : TK P, τ.1 t ≠ 0 := by
    intro t h
    have hex : ∀ j : Fin rk, ∃ u : WeylBlock.torusModel P,
        torusIncl P u = ((torusBasis P j : torusLie P) : P.group.E) := fun j => by
      exact (torusLie_eq_range P).le (torusBasis P j).2
    choose e he using hex
    refine hne t (WeylBlock.torusModel P) (leftExp IT (TK P) t)
      ⟨fun j => e (j.cast C.orbitRank), fun i j => ?_⟩ ?_
    · refine (thetaR_leftExp P _ t _).trans ?_
      rw [he, torusCoord_basis]
      simp only [Fin.cast_inj]
    · rw [h]
      rfl
  obtain ⟨o, ho⟩ := exists_orientation_integral_ne_zero rfl τ h0
  refine ⟨o, τ, ?_, ho⟩
  refine Eq.trans ?_ hprod
  exact congrArg List.prod (congrArg List.ofFn (funext fun l => XT_eq_cx P _))

end CartanDetection

module
public import CartanDetection.Lib.PointSymmetry
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
public import Mathlib.Topology.UniformSpace.Compact
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! Joint smoothness of point reflections. In a neighbourhood of the diagonal use
variable-base normal coordinates. Double the radius of smoothness using a fixed
geodesic midpoint and the reflection identity; this also works at the cut locus. -/
@[expose] public section
noncomputable section
open Manifold TauCeti.Manifold Bundle Set Filter
open scoped Manifold ContDiff Topology Uniformity
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace)

/-- Point symmetry is intrinsic: it commutes with transport by any isometry. -/
theorem map_reflection (g : X.M ≃ᵢ X.M) (p q : X.M) :
    g (X.reflection p q) = X.reflection (g p) (g q) := by
  let I := model X.E
  let Φ := g.toRiemannianIsometry I I
  have h (v : TangentSpace I p) : riemannianExp I X.M (g p) (mfderiv I I g p v) =
      g (riemannianExp I X.M p v) := by
    have hf : (Φ : X.M → X.M) = g := IsometryEquiv.coe_toRiemannianIsometry _
    exact (congrArg (fun f : X.M → X.M => riemannianExp I X.M (f p) (mfderiv I I f p v)) hf).symm.trans
      ((Φ.riemannianExp_mfderiv p v).trans (congrFun hf _))
  obtain ⟨v,rfl⟩ := surjective_riemannianExp_of_compactSpace (I := I) p q
  rw [X.reflection_exp, ← h, ← h, X.reflection_exp, map_neg]

private abbrev pairSmooth (z : X.M × X.M) := ContMDiffAt ((model X.E).prod (model X.E))
  (model X.E) ∞ (fun z : X.M × X.M => X.reflection z.1 z.2) z

private theorem near_diagonal (p : X.M) : ∀ᶠ z in 𝓝 (p,p), X.pairSmooth z := by
  let I := model X.E
  let h := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) p
  have hu := h.localInverse_mem_source
  change (p, riemannianExp I X.M p 0) ∈ _ at hu
  rw [riemannianExp_zero] at hu
  let exp (z : TangentBundle I X.M) := riemannianExp I X.M z.proj z.2
  have hexp : ContMDiff I.tangent I ∞ exp := by
    apply contMDiffOn_univ.mp
    apply contMDiffOn_riemannianExp_tangentBundle.mono
    intro z _; change z.2 ∈ expDomain I X.M z.proj; simp
  have hn := hexp.comp (contMDiff_const (c := (-1 : ℝ)) |>.smul_totalSpace
    (contMDiff_id (I := I.tangent) (M := TangentBundle I X.M)))
  filter_upwards [h.localInverse_open_source.mem_nhds hu] with z hz
  apply ((hn.comp_contMDiffOn h.contMDiffOn_localInverse).congr (f₁ := fun z : X.M × X.M =>
    X.reflection z.1 z.2) ?_).contMDiffAt (h.localInverse_open_source.mem_nhds hz)
  intro y hy
  obtain ⟨a,b⟩ := y
  have eq := h.localInverse_right_inv hy
  change ((h.localInverse (a,b)).proj, exp (h.localInverse (a,b))) = (a,b) at eq
  change X.reflection a b = exp ⟨_, (-1 : ℝ) • _⟩
  refine (congrArg (fun z : X.M × X.M => X.reflection z.1 z.2) eq.symm).trans ?_
  exact (X.reflection_exp ..).trans (by rw [neg_one_smul]; rfl)

private theorem reflection_midpoint (p q : X.M) : ∃ m : X.M,
    X.reflection m q = p ∧ dist p m ≤ dist p q / 2 := by
  let I := model X.E
  obtain ⟨v, hv, hn⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (I := I) (expDomain_eq_univ_of_compactSpace p) q
  let m := maximalGeodesic I X.M p v (1/2)
  have he := X.reflection_at_time p v (1/2) (1/2)
  dsimp only at he
  norm_num at he
  rw [← riemannianExp_def] at he
  refine ⟨m,hv ▸ he,?_⟩
  have heq : riemannianExp I X.M p ((1/2 : ℝ) • v) = m := by
    rw [riemannianExp_def, maximalGeodesic_smul, mul_one]
    rw [(isGeodesicallyCompleteAt_of_compactSpace _).geodesicInterval_eq_univ]
    trivial
  rw [← heq]
  apply (dist_riemannianExp_le p _).trans
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), hn]; linarith

/-- The reflection at p, evaluated at q, is jointly smooth in both points. -/
theorem contMDiff_reflection_apply : ContMDiff ((model X.E).prod (model X.E)) (model X.E) ∞
    (fun z : X.M × X.M => X.reflection z.1 z.2) := by
  let I := model X.E
  have hu : {z | X.pairSmooth z} ∈ 𝓤 X.M := by
    rw [← nhdsSet_diagonal_eq_uniformity, nhdsSet_diagonal, mem_iSup]
    exact X.near_diagonal
  obtain ⟨r,hr,hrS⟩ := Metric.mem_uniformity_dist.mp hu
  have hpow (n : ℕ) (p q : X.M) (hpq : dist p q < 2^n * r) : X.pairSmooth (p,q) := by
    induction n generalizing p q with
    | zero => exact hrS (by simpa using hpq)
    | succ n ih =>
      obtain ⟨m,hm,hd⟩ := X.reflection_midpoint p q
      rw [pow_succ] at hpq
      have hpm : dist p m < 2^n*r := by linarith
      let F (z : X.M × X.M) := X.reflection z.1 m
      let G (z : X.M × X.M) := X.reflection z.1 (X.reflection m z.2)
      have hf : ContMDiffAt (I.prod I) I ∞ F (p,q) := (ih p m hpm).comp (p,q)
        (contMDiffAt_fst.prodMk contMDiffAt_const)
      have hg : ContMDiffAt (I.prod I) I ∞ G (p,q) := by
        have haux : X.pairSmooth (p,X.reflection m q) := by
          rw [hm]; apply ih; simpa using (mul_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) n) hr)
        exact haux.comp (p,q) (contMDiffAt_fst.prodMk
          (((X.symmetry m).choose_spec.1.contMDiffAt).comp _ contMDiffAt_snd))
      have hd' : dist (F (p,q)) (G (p,q)) < 2^n*r := by
        dsimp [F,G]; rw [(X.reflection p).dist_eq, hm, dist_comm]; exact hpm
      apply ((ih _ _ hd').comp (p,q) (hf.prodMk hg)).congr_of_eventuallyEq
      exact Eventually.of_forall fun z => ((congrArg (X.reflection z.1)
        (X.reflection_square m z.2)).symm.trans (X.map_reflection _ _ _))
  intro ⟨p,q⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (dist p q / r) (by norm_num : (1 : ℝ) < 2)
  exact hpow n p q ((div_lt_iff₀ hr).mp hn)

end CartanDetection.SymmetricSpace

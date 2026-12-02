module
public import CartanDetection.Lib.WeylInvariance
public import CartanDetection.Lib.ConstructionLemmasB
public import CartanDetection.Lib.CharacterExp
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Rotation
public import CartanDetection.Lib.TwistedWeylLinear
public import CartanDetection.Lib.TorusProjection

/-! The exponential of the spin isotropy cover on the periods of the isotropy torus: for a
period `u` of `exp_G` in `Lie(T_K)`, the lift `exp_{K̂}(w)` (with `coverD w = u`) is `1` or the
central element `z` according to the parity of `(1/2π) ∑ θ_i(u)` for a spin frame of `𝔭`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module CliffordAlgebra
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Naturality of the exponential between two groups -/

/-- A smooth homomorphism intertwines the exponentials through its differential at `1`. -/
theorem map_tangentExp₂ {H H' : CompactLie}
    (f : ContMDiffMonoidMorphism (model H.E) (model H'.E) ∞ H.G H'.G) (v : H.E) :
    f (mulInvariantExp (I := model H.E) (G := H.G) v) =
      mulInvariantExp (I := model H'.E) (G := H'.G)
        (mfderiv (model H.E) (model H'.E) (f : H.G → H'.G) (1 : H.G) v) := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := (model H.E)) (n := ∞) (by simp) (1 : H.G))
  obtain ⟨D, rfl⟩ := e.surjective v
  have he : f (lieExp D) = lieExp (lieMap f D) := map_lieExp f D
  rw [lieExp_eq_mulInvariantExp, lieExp_eq_mulInvariantExp] at he
  have hd := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap f D
  simp only [leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hd
  change f (mulInvariantExp (I := model H.E) (G := H.G) (e D)) =
    mulInvariantExp (I := model H'.E) (G := H'.G) (mfderiv (model H.E) (model H'.E) f 1 (e D))
  simpa only [e, leftInvariantDerivationLieEquivGroupLieAlgebra_apply] using
    he.trans (congrArg (fun w : H'.E => mulInvariantExp (I := model H'.E) (G := H'.G) w) hd)

/-- The covering map of any cover datum intertwines the exponentials. -/
theorem CoverData.q_exp {X : SymmetricSpace} {P : Presentation X} (C : CoverData P) (w : C.H.E) :
    C.q (mulInvariantExp (I := model C.H.E) (G := C.H.G) w) =
      mulInvariantExp (I := model P.group.E) (G := P.group.G)
        (mfderiv (model C.H.E) (model P.group.E) C.q 1 w) :=
  map_tangentExp₂ (H := C.H) (H' := P.group) ⟨C.q, C.smooth⟩ w

/-- `q (exp w) = exp (coverD w)` for the spin isotropy cover. -/
theorem cover_q_exp {X : SymmetricSpace} (P : Presentation X) (w : (spinCover P).H.E) :
    (spinCover P).q (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w) =
      mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) := by
  rw [coverD_apply]
  exact (spinCover P).q_exp w

/-- The kernel of the covering map is `{1, z}`. -/
theorem cover_ker {X : SymmetricSpace} (P : Presentation X) (h : (spinCover P).H.G) :
    (spinCover P).q h = 1 ↔ h = 1 ∨ h = (spinCover P).z :=
  (spinCover P).kernel h

/-! ### The adjoint action of a one-parameter group on a rotation pair -/

/-- If `ad u` rotates the pair `(x, y)` with speed `a`, then `Ad (exp (s u))` rotates it by the
angle `a s`. -/
theorem adG_exp_pair (H : CompactLie) (u x y : H.E) (a : ℝ)
    (hx : groupBracket H u x = a • y) (hy : groupBracket H u y = -a • x) (s : ℝ) :
    adG H (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) x =
      Real.cos (a * s) • x + Real.sin (a * s) • y := by
  let A : H.E →L[ℝ] H.E := (Module.End.toContinuousLinearMap H.E)
    ((groupLieAlgebraEquivModelVectorSpace (I := model H.E) (G := H.G)).conj
      (LieAlgebra.ad ℝ (GroupLieAlgebra (model H.E) H.G) u))
  have hA (v : H.E) : A v = groupBracket H u v := rfl
  let f : ℝ → H.E := fun s => adG H (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) x
  have hff : f = fun s => (show H.E from tangentAd (I := model H.E)
      (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) x) := funext fun s => by
    change adG H (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) x = _
    rw [adG_eq_adjoint]
    exact (tangentAd_apply (I := model H.E) _ _).symm
  let g : ℝ → H.E := fun s => Real.cos (a * s) • x + Real.sin (a * s) • y
  have hf (t : ℝ) : HasDerivAt f (A (f t)) t := by
    rw [hff]
    exact hasDerivAt_tangentAd_mulInvariantExp_smul_apply (I := model H.E) (G := H.G) u x t
  have hg (t : ℝ) : HasDerivAt g (A (g t)) t := by
    have e : A (g t) = (-(a * Real.sin (a * t))) • x + (a * Real.cos (a * t)) • y := by
      change A (Real.cos (a * t) • x + Real.sin (a * t) • y) = _
      rw [map_add, map_smul, map_smul, hA, hA, hx, hy]
      module
    rw [e]
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (a * s)) (-(a * Real.sin (a * t))) t := by
      convert ((hasDerivAt_id' t).const_mul a).cos using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (a * s)) (a * Real.cos (a * t)) t := by
      convert ((hasDerivAt_id' t).const_mul a).sin using 1
      ring
    exact (h1.smul_const x).add (h2.smul_const y)
  have hv : ∀ _ : ℝ, LipschitzOnWith ‖A‖₊ A Set.univ :=
    fun _ => A.lipschitzWith.lipschitzOnWith
  have hinitial : f 0 = g 0 := by
    have e0 : mulInvariantExp (I := model H.E) (G := H.G) ((0 : ℝ) • u) = 1 := by
      rw [zero_smul]
      exact mulInvariantExp_zero
    change adG H (mulInvariantExp (I := model H.E) (G := H.G) ((0 : ℝ) • u)) x =
      Real.cos (a * 0) • x + Real.sin (a * 0) • y
    rw [e0, adG_one]
    simp
  have hfg : f = g := ODE_solution_unique_univ (K := ‖A‖₊)
    (v := fun _ => A) (s := fun _ => Set.univ) (t₀ := 0) hv
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) hinitial
  exact congrFun hfg s

/-- Second vector of a rotation pair. -/
theorem adG_exp_pair' (H : CompactLie) (u x y : H.E) (a : ℝ)
    (hx : groupBracket H u x = a • y) (hy : groupBracket H u y = -a • x) (s : ℝ) :
    adG H (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) y =
      Real.cos (a * s) • y - Real.sin (a * s) • x := by
  have h := adG_exp_pair H u y (-x) a (by rw [hy]; module)
    (by rw [gb_neg_right, hx]; module) s
  rw [h]; module

/-- A vector commuting with `u` is fixed by `Ad (exp (s u))`. -/
theorem adG_exp_fixed (H : CompactLie) (u x : H.E) (hx : groupBracket H u x = 0) (s : ℝ) :
    adG H (mulInvariantExp (I := model H.E) (G := H.G) (s • u)) x = x := by
  have h0 : groupBracket H u 0 = 0 := by
    have := gb_smul_right H 0 u 0
    rwa [zero_smul, zero_smul] at this
  have h := adG_exp_pair H u x 0 0 (by rw [hx]; module) (by rw [h0]; module) s
  rw [h]; simp

/-! ### The second projection of a pulled-back cover -/

namespace CoverData
variable {X : SymmetricSpace} (P : Presentation X)
variable {S A : Type} [Group S] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [IsTopologicalGroup S] [Group A] [TopologicalSpace A] [T2Space A]
    (i : P.isotropy →ₜ* A) (p : S →ₜ* A) (onto : Function.Surjective p)
    (z : S) (hz : z ≠ 1) (ker : ∀ s, p s = 1 ↔ s = 1 ∨ s = z)

/-- The projection of the fibre product to the covering factor. -/
def pullbackSnd : (pullback P i p onto z hz ker).H.G →* S :=
  (MonoidHom.snd P.isotropy S).comp
    (Subgroup.subtype ((i.toMonoidHom.comp (MonoidHom.fst P.isotropy S)).eqLocus
      (p.toMonoidHom.comp (MonoidHom.snd P.isotropy S))))

theorem continuous_pullbackSnd : Continuous (pullbackSnd P i p onto z hz ker) :=
  continuous_snd.comp continuous_subtype_val

theorem q_mem_isotropy (C : CoverData P) (h : C.H.G) : C.q h ∈ P.isotropy :=
  (C.image _).mp ⟨h, rfl⟩

theorem pullbackSnd_spec (h : (pullback P i p onto z hz ker).H.G) :
    p (pullbackSnd P i p onto z hz ker h) =
      i ⟨(pullback P i p onto z hz ker).q h, q_mem_isotropy P _ h⟩ :=
  (Subtype.prop (p := fun x : P.isotropy × S => i x.1 = p x.2) h).symm

theorem pullback_eq_one (h : (pullback P i p onto z hz ker).H.G)
    (hq : (pullback P i p onto z hz ker).q h = 1) (hs : pullbackSnd P i p onto z hz ker h = 1) :
    h = 1 :=
  Subtype.ext (Prod.ext (Subtype.ext hq) hs)

theorem pullback_eq_z (h : (pullback P i p onto z hz ker).H.G)
    (hq : (pullback P i p onto z hz ker).q h = 1) (hs : pullbackSnd P i p onto z hz ker h = z) :
    h = (pullback P i p onto z hz ker).z :=
  Subtype.ext (Prod.ext (Subtype.ext hq) hs)

/-- Uniqueness of lifts along the covering factor: the covering component of a one-parameter
group of the fibre product is any continuous path through `1` with the same projection. -/
theorem pullbackSnd_exp (w : (pullback P i p onto z hz ker).H.E) (c : ℝ → S) (hc : Continuous c)
    (c0 : c 0 = 1)
    (hpc : ∀ (t : ℝ) (hm : mulInvariantExp (I := model P.group.E) (G := P.group.G)
        (t • mfderiv (model (pullback P i p onto z hz ker).H.E) (model P.group.E)
          (pullback P i p onto z hz ker).q 1 w) ∈ P.isotropy),
      p (c t) = i ⟨_, hm⟩) (t : ℝ) :
    pullbackSnd P i p onto z hz ker
      (mulInvariantExp (I := model (pullback P i p onto z hz ker).H.E)
        (G := (pullback P i p onto z hz ker).H.G) (t • w)) = c t := by
  let C := pullback P i p onto z hz ker
  let γ : ℝ → C.H.G := fun t => mulInvariantExp (I := model C.H.E) (G := C.H.G) (t • w)
  have hγ : Continuous γ :=
    (contMDiff_mulInvariantExp_smul (I := model C.H.E) (G := C.H.G) w).continuous
  have hq (t : ℝ) : C.q (γ t) = mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (t • mfderiv (model C.H.E) (model P.group.E) C.q 1 w) :=
    (C.q_exp (t • w)).trans (congrArg
      (fun v : P.group.E => mulInvariantExp (I := model P.group.E) (G := P.group.G) v)
      ((mfderiv (model C.H.E) (model P.group.E) C.q 1).map_smul t w))
  let d : ℝ → S := fun t => pullbackSnd P i p onto z hz ker (γ t) * (c t)⁻¹
  have hd : Continuous d := ((continuous_pullbackSnd P i p onto z hz ker).comp hγ).mul hc.inv
  have hm (t : ℝ) : d t ∈ ({1, z} : Set S) := by
    have h1 : p (d t) = 1 := by
      change p (pullbackSnd P i p onto z hz ker (γ t) * (c t)⁻¹) = 1
      rw [map_mul, map_inv, pullbackSnd_spec, mul_inv_eq_one]
      have hmem : mulInvariantExp (I := model P.group.E) (G := P.group.G)
          (t • mfderiv (model C.H.E) (model P.group.E) C.q 1 w) ∈ P.isotropy := by
        rw [← hq t]; exact q_mem_isotropy P C _
      rw [hpc t hmem]
      exact congrArg i (Subtype.ext (hq t))
    exact (ker _).mp h1
  have hconst : d t = d 0 := isPreconnected_univ.constant_of_mapsTo
    ((Set.finite_singleton z).insert 1).isDiscrete hd.continuousOn (fun g _ => hm g)
    (Set.mem_univ t) (Set.mem_univ 0)
  have h0 : d 0 = 1 := by
    change pullbackSnd P i p onto z hz ker (mulInvariantExp (I := model C.H.E) (G := C.H.G)
      ((0 : ℝ) • w)) * (c 0)⁻¹ = 1
    rw [zero_smul, c0, inv_one, mul_one]
    have : mulInvariantExp (I := model C.H.E) (G := C.H.G) (0 : C.H.E) = 1 := mulInvariantExp_zero
    rw [this, map_one]
  have hfin : pullbackSnd P i p onto z hz ker (γ t) * (c t)⁻¹ = 1 := hconst.trans h0
  exact mul_inv_eq_one.mp hfin

end CoverData

/-! ### The period statement for a cover datum -/

section Period
variable {X : SymmetricSpace} (P : Presentation X)

/-- The statement of `cover_exp_period` for an arbitrary cover datum. -/
def PeriodProp (C : CoverData P) : Prop :=
  ∀ {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (_ : IsSpinFrame P θ b) (w : C.H.E)
    (hw : mfderiv (model C.H.E) (model P.group.E) C.q 1 w ∈ torusLie P)
    (_ : mulInvariantExp (I := model P.group.E) (G := P.group.G)
      (mfderiv (model C.H.E) (model P.group.E) C.q 1 w) = 1),
    (mulInvariantExp (I := model C.H.E) (G := C.H.G) w = 1 ∧
        Real.cos ((1 / 2) * ∑ i, θ i ⟨_, hw⟩) = 1) ∨
    (mulInvariantExp (I := model C.H.E) (G := C.H.G) w = C.z ∧
        Real.cos ((1 / 2) * ∑ i, θ i ⟨_, hw⟩) = -1)

theorem B_comb (x y v : TangentSpace (model P.group.E) (1 : P.group.G)) (c s : ℝ) :
    P.B (c • x + s • y) v = c * P.B x v + s * P.B y v := by
  simp

theorem B_add_add (x y : TangentSpace (model P.group.E) (1 : P.group.G)) :
    P.B (x + y) (x + y) = P.B x x + P.B x y + P.B y x + P.B y y := by
  simp only [map_add, LinearMap.add_apply]; ring

variable {P}

/-- On a period of the torus every rotation angle of a spin frame is a multiple of `2π`. -/
theorem IsSpinFrame.cos_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1)
    (i : Fin r) : Real.cos (θ i u) = 1 := by
  have h := adG_exp_pair P.group u (b (.inl (i, false))) (b (.inl (i, true))) (θ i u)
    (hθ.2.1 i u).1 (hθ.2.1 i u).2 1
  rw [one_smul, h1, adG_one, mul_one] at h
  have h2 := congrArg (fun v : P.group.E => P.B v (b (.inl (i, false)) : P.group.E)) h
  have h3 := B_comb P (b (.inl (i, false)) : P.group.E) (b (.inl (i, true)) : P.group.E)
    (b (.inl (i, false)) : P.group.E) (Real.cos (θ i u)) (Real.sin (θ i u))
  have h4 := hθ.1 (.inl (i, false)) (.inl (i, false))
  have h5 := hθ.1 (.inl (i, true)) (.inl (i, false))
  rw [ite_eq_left rfl] at h4
  rw [ite_eq_right (by simp)] at h5
  have h6 : (1 : ℝ) = Real.cos (θ i u) * 1 + Real.sin (θ i u) * 0 :=
    h4.symm.trans ((h2.trans h3).trans
      (congrArg₂ (fun p q : ℝ => Real.cos (θ i u) * p + Real.sin (θ i u) * q) h4 h5))
  linarith

theorem IsSpinFrame.sin_half_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1)
    (i : Fin r) : Real.sin (θ i u / 2) = 0 := by
  have h := hθ.cos_period u h1 i
  have h2 := Real.cos_sq (θ i u / 2)
  have h3 := Real.sin_sq_add_cos_sq (θ i u / 2)
  rw [show 2 * (θ i u / 2) = θ i u by ring, h] at h2
  have : Real.sin (θ i u / 2) ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

/-- With no tangent directions the frame is empty and the cover is `K × {±1}`. -/
theorem periodProp_trivial (hs : Subsingleton P.tangentPart)
    (onto : Function.Surjective (1 : ℤˣ →ₜ* Unit)) (hz : (-1 : ℤˣ) ≠ 1)
    (ker : ∀ s : ℤˣ, (1 : ℤˣ →ₜ* Unit) s = 1 ↔ s = 1 ∨ s = -1) :
    PeriodProp P (CoverData.pullback (A := Unit) P 1 (1 : ℤˣ →ₜ* Unit) onto (-1) hz ker) := by
  intro r k θ b hθ w hw h1
  left
  constructor
  · have hs1 := CoverData.pullbackSnd_exp P 1 (1 : ℤˣ →ₜ* Unit) onto (-1) hz ker w (fun _ => 1)
      continuous_const rfl (fun _ _ => Subsingleton.elim _ _) 1
    rw [one_smul] at hs1
    refine CoverData.pullback_eq_one P 1 (1 : ℤˣ →ₜ* Unit) onto (-1) hz ker _ ?_ hs1
    rw [CoverData.q_exp]
    exact h1
  · have he : IsEmpty (Fin r) := ⟨fun i => b.ne_zero (.inl (i, false)) (Subsingleton.elim _ _)⟩
    simp

/-! ### The Clifford path over a torus one-parameter group -/

section Spin
variable {r k : ℕ} {θ : Fin r → Weight P}
  {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}

theorem tangentQuadratic_apply (v : P.tangentPart) :
    P.tangentQuadratic v = P.B (v : P.group.E) (v : P.group.E) := rfl

theorem IsSpinFrame.quad (hθ : IsSpinFrame P θ b) (m : (Fin r × Bool) ⊕ Fin k) :
    P.tangentQuadratic (b m) = 1 := by
  rw [tangentQuadratic_apply, hθ.1, ite_eq_left rfl]

theorem IsSpinFrame.isOrtho (hθ : IsSpinFrame P θ b) {m n : (Fin r × Bool) ⊕ Fin k}
    (h : m ≠ n) : P.tangentQuadratic.IsOrtho (b m) (b n) := by
  rw [QuadraticMap.isOrtho_def, tangentQuadratic_apply, tangentQuadratic_apply,
    tangentQuadratic_apply]
  have h1 := B_add_add P (b m : P.group.E) (b n : P.group.E)
  have h2 := hθ.1 m n
  have h3 := hθ.1 n m
  rw [ite_eq_right h] at h2
  rw [ite_eq_right (Ne.symm h)] at h3
  refine h1.trans ?_
  rw [h2, h3]; ring

/-- The spin lift of the rotation by `φ` in the `i`-th plane of the frame. -/
def spinFactor (hθ : IsSpinFrame P θ b) (i : Fin r) (φ : ℝ) : spinGroup P.tangentQuadratic :=
  spinRotation P.tangentQuadratic (b (.inl (i, false))) (b (.inl (i, true))) (hθ.quad _)
    (hθ.quad _) (hθ.isOrtho (by simp)) (-(φ / 2))

theorem continuous_spinFactor (hθ : IsSpinFrame P θ b) (i : Fin r) :
    Continuous (spinFactor hθ i) :=
  (continuous_spinRotation P.tangentQuadratic _ _ (hθ.quad _) (hθ.quad _)
    (hθ.isOrtho (by simp))).comp (continuous_id.div_const 2).neg

theorem spinFactor_zero (hθ : IsSpinFrame P θ b) (i : Fin r) : spinFactor hθ i 0 = 1 := by
  simp [spinFactor]

theorem circle_sq (φ : ℝ) : ((Circle.exp (-(φ / 2)) : ℂ) ^ 2) =
    Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem circle_sq_re (φ : ℝ) : ((Circle.exp (-(φ / 2)) : ℂ) ^ 2).re = Real.cos φ := by
  rw [circle_sq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem circle_sq_im (φ : ℝ) : ((Circle.exp (-(φ / 2)) : ℂ) ^ 2).im = -Real.sin φ := by
  rw [circle_sq, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem spinFactor_left (hθ : IsSpinFrame P θ b) (i : Fin r) (φ : ℝ) :
    spinVectorAction P.tangentQuadratic (spinFactor hθ i φ) (b (.inl (i, false))) =
      Real.cos φ • b (.inl (i, false)) + Real.sin φ • b (.inl (i, true)) := by
  unfold spinFactor
  rw [spinRotation_eq_spinCircle, spinVectorAction_spinCircle_left, hθ.quad, mul_one,
    circle_sq_re, circle_sq_im]
  module

theorem spinFactor_right (hθ : IsSpinFrame P θ b) (i : Fin r) (φ : ℝ) :
    spinVectorAction P.tangentQuadratic (spinFactor hθ i φ) (b (.inl (i, true))) =
      Real.cos φ • b (.inl (i, true)) - Real.sin φ • b (.inl (i, false)) := by
  unfold spinFactor
  rw [spinRotation_eq_spinCircle, spinVectorAction_spinCircle_right, hθ.quad, mul_one,
    circle_sq_re, circle_sq_im]
  module

theorem spinFactor_fixed (hθ : IsSpinFrame P θ b) (i : Fin r) (φ : ℝ)
    (m : (Fin r × Bool) ⊕ Fin k) (h1 : m ≠ .inl (i, false)) (h2 : m ≠ .inl (i, true)) :
    spinVectorAction P.tangentQuadratic (spinFactor hθ i φ) (b m) = b m := by
  unfold spinFactor
  rw [spinRotation_eq_spinCircle]
  exact spinVectorAction_spinCircle_of_isOrtho _ _ (hθ.isOrtho h1.symm) (hθ.isOrtho h2.symm) _

/-- The action of a product of plane rotations on the frame. -/
theorem spinProd_act (hθ : IsSpinFrame P θ b) (φ : Fin r → ℝ) (L : List (Fin r))
    (hL : L.Nodup) :
    (∀ j, spinVectorAction P.tangentQuadratic (L.map fun i => spinFactor hθ i (φ i)).prod
        (b (.inl (j, false))) = if j ∈ L then
          Real.cos (φ j) • b (.inl (j, false)) + Real.sin (φ j) • b (.inl (j, true))
        else b (.inl (j, false))) ∧
    (∀ j, spinVectorAction P.tangentQuadratic (L.map fun i => spinFactor hθ i (φ i)).prod
        (b (.inl (j, true))) = if j ∈ L then
          Real.cos (φ j) • b (.inl (j, true)) - Real.sin (φ j) • b (.inl (j, false))
        else b (.inl (j, true))) ∧
    (∀ j, spinVectorAction P.tangentQuadratic (L.map fun i => spinFactor hθ i (φ i)).prod
        (b (.inr j)) = b (.inr j)) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.mp hL
    obtain ⟨ih1, ih2, ih3⟩ := ih hL'
    simp only [List.map_cons, List.prod_cons, spinVectorAction_mul, mul_apply_eq_comp]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · rw [ih1]
      by_cases hj : j ∈ L
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [ite_eq_left hj, ite_eq_left (List.mem_cons_of_mem _ hj), map_add, map_smul, map_smul,
          spinFactor_fixed hθ i _ _ (by simp [hji]) (by simp),
          spinFactor_fixed hθ i _ _ (by simp) (by simp [hji])]
      · rw [ite_eq_right hj]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left List.mem_cons_self, spinFactor_left]
        · rw [ite_eq_right (by simp [hji, hj]), spinFactor_fixed hθ i _ _ (by simp [hji]) (by simp)]
    · rw [ih2]
      by_cases hj : j ∈ L
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [ite_eq_left hj, ite_eq_left (List.mem_cons_of_mem _ hj), map_sub, map_smul, map_smul,
          spinFactor_fixed hθ i _ _ (by simp) (by simp [hji]),
          spinFactor_fixed hθ i _ _ (by simp [hji]) (by simp)]
      · rw [ite_eq_right hj]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left List.mem_cons_self, spinFactor_right]
        · rw [ite_eq_right (by simp [hji, hj]), spinFactor_fixed hθ i _ _ (by simp) (by simp [hji])]
    · rw [ih3, spinFactor_fixed hθ i _ _ (by simp) (by simp)]

/-- The Clifford path covers the isotropy action of the torus one-parameter group. -/
theorem spin_path_proj (hθ : IsSpinFrame P θ b) (u : torusLie P) (t : ℝ)
    (hm : mulInvariantExp (I := model P.group.E) (G := P.group.G) (t • (u : P.group.E)) ∈
      P.isotropy) :
    spinToSpecialOrthogonal P.tangentQuadratic
        ((List.finRange r).map fun i => spinFactor hθ i (θ i u * t)).prod =
      P.isotropySO ⟨_, hm⟩ := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro m
  apply Subtype.ext
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, coe_spinToSpecialOrthogonal_apply]
  change _ = P.adj (mulInvariantExp (I := model P.group.E) (G := P.group.G)
    (t • (u : P.group.E))) (b m)
  rw [show P.adj (mulInvariantExp (I := model P.group.E) (G := P.group.G)
    (t • (u : P.group.E))) = adG P.group _ from (adG_eq_adjoint _ _).symm]
  obtain ⟨h1, h2, h3⟩ := spinProd_act hθ (fun i => θ i u * t) (List.finRange r)
    (List.nodup_finRange r)
  rcases m with ⟨j, _ | _⟩ | j
  · rw [h1, ite_eq_left (List.mem_finRange j),
      adG_exp_pair _ _ _ _ _ (hθ.2.1 j u).1 (hθ.2.1 j u).2]
    rfl
  · rw [h2, ite_eq_left (List.mem_finRange j),
      adG_exp_pair' _ _ _ _ _ (hθ.2.1 j u).1 (hθ.2.1 j u).2]
    rfl
  · rw [h3, adG_exp_fixed _ _ _ (hθ.2.2 u j)]

theorem spinFactor_period (hθ : IsSpinFrame P θ b) (hne : P.tangentQuadratic ≠ 0) (i : Fin r)
    (a : ℝ) (ha : Real.sin (a / 2) = 0) :
    (spinFactor hθ i a = 1 ∧ Real.cos (a / 2) = 1) ∨
    (spinFactor hθ i a = spinGroup.negOne _ hne ∧ Real.cos (a / 2) = -1) := by
  have h3 := Real.sin_sq_add_cos_sq (a / 2)
  rw [ha] at h3
  have hc : Real.cos (a / 2) = 1 ∨ Real.cos (a / 2) = -1 := sq_eq_one_iff.mp (by linarith)
  rcases hc with hc | hc
  · left
    refine ⟨Subtype.ext ?_, hc⟩
    simp [spinFactor, Real.cos_neg, Real.sin_neg, ha, hc, hθ.quad]
  · right
    refine ⟨Subtype.ext ?_, hc⟩
    rw [spinGroup.coe_negOne]
    simp [spinFactor, Real.cos_neg, Real.sin_neg, ha, hc, hθ.quad]

theorem spinProd_period (hθ : IsSpinFrame P θ b) (hne : P.tangentQuadratic ≠ 0) (a : Fin r → ℝ)
    (ha : ∀ i, Real.sin (a i / 2) = 0) (L : List (Fin r)) :
    ((L.map fun i => spinFactor hθ i (a i)).prod = 1 ∧
      Real.cos (L.map fun i => a i / 2).sum = 1) ∨
    ((L.map fun i => spinFactor hθ i (a i)).prod = spinGroup.negOne _ hne ∧
      Real.cos (L.map fun i => a i / 2).sum = -1) := by
  induction L with
  | nil => left; simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.cos_add]
    have hs := ha i
    rcases spinFactor_period hθ hne i (a i) (ha i) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4, hs]
    · left; simp
    · right; simp
    · right; simp
    · left; simp

set_option maxHeartbeats 2000000 in
/-- The period statement for the pullback of `Spin(𝔭) → SO(𝔭)` along the isotropy action. -/
theorem periodProp_spin [CompactSpace (spinGroup P.tangentQuadratic)]
    (hne : P.tangentQuadratic ≠ 0)
    (cont : Continuous (spinToSpecialOrthogonal P.tangentQuadratic))
    (onto : Function.Surjective (spinToSpecialOrthogonal P.tangentQuadratic))
    (hz : spinGroup.negOne P.tangentQuadratic hne ≠ 1)
    (ker : ∀ s, spinToSpecialOrthogonal P.tangentQuadratic s = 1 ↔
      s = 1 ∨ s = spinGroup.negOne _ hne) :
    PeriodProp P (CoverData.pullback P P.isotropySO
      ⟨spinToSpecialOrthogonal P.tangentQuadratic, cont⟩ onto (spinGroup.negOne _ hne) hz
      ker) := by
  intro r k θ b hθ w hw h1
  let u : torusLie P := ⟨_, hw⟩
  let c : ℝ → spinGroup P.tangentQuadratic := fun t =>
    ((List.finRange r).map fun i => spinFactor hθ i (θ i u * t)).prod
  have hc : Continuous c := continuous_list_prod _ fun i _ =>
    (continuous_spinFactor hθ i).comp (continuous_const.mul continuous_id)
  have c0 : c 0 = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rw [mul_zero, spinFactor_zero]
  have hs1 := CoverData.pullbackSnd_exp P P.isotropySO
    ⟨spinToSpecialOrthogonal P.tangentQuadratic, cont⟩ onto _ hz ker w c hc c0
    (fun t hm => spin_path_proj hθ u t hm) 1
  rw [one_smul] at hs1
  have hq := (CoverData.pullback P P.isotropySO
    ⟨spinToSpecialOrthogonal P.tangentQuadratic, cont⟩ onto _ hz ker).q_exp w
  rw [h1] at hq
  have hc1 : c 1 = ((List.finRange r).map fun i => spinFactor hθ i (θ i u)).prod := by
    change ((List.finRange r).map fun i => spinFactor hθ i (θ i u * 1)).prod = _
    simp only [mul_one]
  have hsum : ((List.finRange r).map fun i => θ i u / 2).sum = (1 / 2) * ∑ i, θ i u := by
    rw [Finset.mul_sum, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    ring
  rcases spinProd_period hθ hne (fun i => θ i u) (fun i => hθ.sin_half_period u h1 i)
    (List.finRange r) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact ⟨CoverData.pullback_eq_one P _ _ onto _ hz ker _ hq (hs1.trans (hc1.trans h3)),
      by rw [← hsum]; exact h4⟩
  · right
    exact ⟨CoverData.pullback_eq_z P _ _ onto _ hz ker _ hq (hs1.trans (hc1.trans h3)),
      by rw [← hsum]; exact h4⟩

end Spin

variable (P)

theorem spinCover_periodProp : PeriodProp P (spinCover P) := by
  by_cases h : Subsingleton P.tangentPart
  · have e : spinCover P = CoverData.pullback (A := Unit) P 1 (1 : ℤˣ →ₜ* Unit)
        (fun _ => ⟨1, Subsingleton.elim _ _⟩) (-1) (by decide)
        (fun s => ⟨fun _ => Int.units_eq_one_or s, fun _ => rfl⟩) := by
      unfold spinCover
      exact dite_eq_left h
    rw [e]
    exact periodProp_trivial h _ _ _
  · unfold spinCover
    rw [dite_eq_right h]
    have hcpt : CompactSpace (spinGroup P.tangentQuadratic) := isCompact_iff_compactSpace.mp
      ((isCompact_spinGroup_iff_posDef_or_negDef _
        P.tangentQuadratic_pos.anisotropic.nondegenerate).mpr (.inl P.tangentQuadratic_pos))
    exact periodProp_spin _ _ _ _ _

variable {P}

/-- **The exponential of the spin isotropy cover on torus periods.** -/
theorem cover_exp_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b)
    (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) = 1) :
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w = 1 ∧
        Real.cos ((1 / 2) * ∑ i, θ i ⟨coverD P w, hw⟩) = 1) ∨
    (mulInvariantExp (I := model (spinCover P).H.E) (G := (spinCover P).H.G) w =
        (spinCover P).z ∧
        Real.cos ((1 / 2) * ∑ i, θ i ⟨coverD P w, hw⟩) = -1) := by
  revert hw h1
  rw [coverD_apply]
  intro hw h1
  exact spinCover_periodProp P hθ w hw h1

/-- A weight of a module of the cover with central sign `-1`, evaluated on a torus period,
exponentiates to the sign of the spin half-sum. -/
theorem cover_weight_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (W : UnitaryRep (spinCover P).H)
    (hz : W.act (spinCover P).z = -1)
    (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) = 1)
    (v : W.V) (hv : v ≠ 0) (ν : ℝ) (h : repD W w v = ((ν : ℂ) * Complex.I) • v) :
    Complex.exp ((ν : ℂ) * Complex.I) =
      ((Real.cos ((1 / 2) * ∑ i, θ i ⟨coverD P w, hw⟩) : ℝ) : ℂ) := by
  have he := act_exp_eigen W w v _ h
  rcases cover_exp_period hθ w hw h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, map_one] at he
    have h4 : Complex.exp ((ν : ℂ) * Complex.I) • v = (1 : ℂ) • v := by
      rw [one_smul]; exact he.symm
    rw [h3, smul_left_injective ℂ hv h4]
    simp
  · rw [h2, hz] at he
    have h4 : Complex.exp ((ν : ℂ) * Complex.I) • v = (-1 : ℂ) • v := by
      rw [neg_one_smul]; exact he.symm
    rw [h3, smul_left_injective ℂ hv h4]
    simp

/-- Integrality of weights of the cover on torus periods, shifted by the spin half-sum. -/
theorem cover_weight_period_int {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (W : UnitaryRep (spinCover P).H)
    (hz : W.act (spinCover P).z = -1)
    (w : (spinCover P).H.E) (hw : coverD P w ∈ torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (coverD P w) = 1)
    (v : W.V) (hv : v ≠ 0) (ν : ℝ) (h : repD W w v = ((ν : ℂ) * Complex.I) • v) :
    ∃ n : ℤ, ν = (1 / 2) * ∑ i, θ i ⟨coverD P w, hw⟩ + n * (2 * Real.pi) := by
  have h2 := cover_weight_period hθ W hz w hw h1 v hv ν h
  set s : ℝ := (1 / 2) * ∑ i, θ i ⟨coverD P w, hw⟩ with hs
  have hsin : Real.sin s = 0 := by
    have h3 := Real.sin_sq_add_cos_sq s
    have h4 : Real.cos s ^ 2 = 1 := by
      rcases cover_exp_period hθ w hw h1 with ⟨-, h5⟩ | ⟨-, h5⟩ <;> rw [← hs] at h5 <;>
        rw [h5] <;> norm_num
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have h5 : Complex.exp ((s : ℂ) * Complex.I) = ((Real.cos s : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
    simp
  rw [← h5, Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, ?_⟩
  have h6 := congrArg Complex.im hn
  simpa using h6

end Period
end CartanDetection

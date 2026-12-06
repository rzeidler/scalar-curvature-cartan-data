module
public import CartanDetection.Lib.PointConstruction
public import CartanDetection.Lib.PointClasses
public import CartanDetection.Lib.BiInvariant
public import CartanDetection.Lib.ProductFubini

/-! The orientation identity for a compact simply connected group `H`, from the degree machinery
of the trivial presentation of the point by `H`. There the twisted Weyl map is the Weyl map
`H/T × T → H`, and for a datum without odd factors the pullback of the product of the
fundamental odd characters is the torus class times `ch(Δ_K)` times the virtual dimension of
`W⁰ - W¹`. This class is concentrated in the top degree and has nonzero integral. Injectivity of
the pullback on products of odd characters transfers both facts to `H`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

/-! ### Classes concentrated in one degree -/

section Pure
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- A total class concentrated in degree `n`. -/
def IsPureDeg (n : ℕ) (x : deRhamAlgebra I M) : Prop := ∀ k, k ≠ n → x k = 0

theorem IsPureDeg.eq_of {n : ℕ} {x : deRhamAlgebra I M} (hx : IsPureDeg n x) :
    x = DirectSum.of _ n (x n) := by
  apply DFinsupp.ext
  intro k
  by_cases hk : k = n
  · subst hk
    rw [DirectSum.of_eq_same]
  · rw [hx k hk, DirectSum.of_eq_of_ne _ _ _ hk]

theorem isPureDeg_of (n : ℕ) (y : deRhamCohomology I M n) :
    IsPureDeg n (DirectSum.of (deRhamCohomology I M) n y) := fun _ hk =>
  DirectSum.of_eq_of_ne _ _ _ hk

theorem IsPureDeg.mul {i j : ℕ} {x y : deRhamAlgebra I M} (hx : IsPureDeg i x)
    (hy : IsPureDeg j y) : IsPureDeg (i + j) (x * y) := by
  rw [hx.eq_of, hy.eq_of, DirectSum.of_mul_of]
  exact isPureDeg_of _ _

theorem IsPureDeg.smul {n : ℕ} {x : deRhamAlgebra I M} (hx : IsPureDeg n x) (c : ℝ) :
    IsPureDeg n (c • x) := fun k hk => by
  rw [DirectSum.smul_apply, hx k hk, smul_zero]

theorem IsPureDeg.congr {n : ℕ} {x y : deRhamAlgebra I M} (h : x = y) (hy : IsPureDeg n y) :
    IsPureDeg n x := h ▸ hy

theorem IsPureDeg.deg_eq {m n : ℕ} {x : deRhamAlgebra I M} (h : m = n) (hx : IsPureDeg m x) :
    IsPureDeg n x := h ▸ hx

theorem IsPureDeg.of_smul {n : ℕ} {x : deRhamAlgebra I M} {c : ℝ} (hc : c ≠ 0)
    (hx : IsPureDeg n (c • x)) : IsPureDeg n x := fun k hk => by
  have h := hx k hk
  rw [DirectSum.smul_apply] at h
  exact (smul_eq_zero.mp h).resolve_left hc

theorem pullback_apply (f : M → M') (hf : ContMDiff I I' ∞ f) (x : deRhamAlgebra I' M') (k : ℕ) :
    pullback f hf x k = deRhamCohomology.map f hf k (x k) :=
  DirectSum.lmap_apply _ _ _

theorem IsPureDeg.pullback {n : ℕ} {x : deRhamAlgebra I' M'} (hx : IsPureDeg n x)
    (f : M → M') (hf : ContMDiff I I' ∞ f) : IsPureDeg n (pullback f hf x) := fun k hk => by
  rw [pullback_apply, hx k hk, map_zero]

end Pure

namespace OrientationAssembly

variable (H : CompactLie) [SimplyConnectedSpace H.G]

local notation "IF" => model (FlagManifold.E (pointPresentation H))
local notation "IN" => flagTorusModel (pointPresentation H)
local notation "RF" => FormAlg IF (Flag (pointPresentation H)) ℂ
local notation "dF" => finrank ℝ (FlagManifold.E (pointPresentation H))
local notation "dT" => finrank ℝ (WeylBlock.torusModel (pointPresentation H))
local notation "P₀" => pointPresentation H
local notation "dN" =>
  finrank ℝ (FlagManifold.E (pointPresentation H) × WeylBlock.torusModel (pointPresentation H))

attribute [local instance] centerAlgebra

set_option maxHeartbeats 4000000 in
/-- **The orientation identity from a datum of the point without odd factors.** -/
theorem orientation_of_construction (C : Construction (pointPresentation H))
    (hcount : C.datum.count = 0)
    (hdim : finrank ℂ C.datum.even.V ≠ finrank ℂ C.datum.odd.V) :
    FundamentalOrientationIdentity C.reps := by
  obtain ⟨oF⟩ := exists_orientationFlag P₀
  have oN : Manifold.Orientation IN (Flag P₀ × TK P₀) (Fin dN) :=
    (flagTorus_finrank P₀).symm ▸ CartanDetection.oN P₀
  obtain ⟨oX⟩ := exists_orientationX P₀
  obtain ⟨tcl, ht, hm, b₀, hb₀, hb₀N⟩ := exists_torusClass_nondegenerate P₀ C oF oN
  obtain ⟨ε, hε, hprod⟩ := pullback_prod_eq P₀ C tcl ht hm
  obtain ⟨a, ha, hchar⟩ := character_identity_classes P₀ C
  obtain ⟨κ, hκ⟩ := exists_product_const P₀ oF oN tcl
  obtain ⟨w, hw, hE⟩ := exists_euler_const P₀ oF oX
  have hodd : oddProduct C.datum = 1 := by
    have key : ∀ (n : ℕ) (f : Fin n → deRhamAlgebra (model pointSpace.E) pointSpace.M),
        n = 0 → (List.ofFn f).prod = 1 := by
      rintro n f rfl
      simp
    exact key _ _ hcount
  have hJ : a • jacClass P₀ C = reCl ((chF P₀ (weylElt P₀) : Subring.center RF) : RF) *
      pullback (flagToSpace P₀) (flagToSpace_smooth P₀)
        (coverCharacter P₀ C.datum.even - coverCharacter P₀ C.datum.odd) := by
    refine hchar.trans (congrArg _ ?_)
    refine Eq.trans ?_
      (map_sub (pullback (flagToSpace P₀) (flagToSpace_smooth P₀)) _ _).symm
    exact congrArg₂ _ (pullback_coverCharacter _ _).symm (pullback_coverCharacter _ _).symm
  have hΨ : pullback (twistedWeylMap P₀).val (twistedWeyl_smooth P₀)
        (C.reps.map oddCharacter).prod =
      ε • (pullback Prod.snd (snd_smooth P₀) (DirectSum.of _ dT tcl) *
        pullback Prod.fst (fst_smooth P₀) (jacClass P₀ C)) := by
    refine hprod.trans ?_
    have h1 : jacClass P₀ C * pullback (flagToSpace P₀) (flagToSpace_smooth P₀)
        (oddProduct C.datum) = jacClass P₀ C := by
      rw [hodd, pullback_one, mul_one]
    rw [h1]
  have hδpure : IsPureDeg (finrank ℝ pointSpace.E)
      (coverCharacter P₀ C.datum.even - coverCharacter P₀ C.datum.odd) := fun k hk =>
    deRham_eq_zero_of_lt (by rw [pointE_finrank] at hk ⊢; omega) _
  have hκ0 : κ ≠ 0 := by
    intro h0
    apply hb₀N
    rw [hκ, h0, zero_mul]
  -- the pullback of the product has nonzero top integral
  have hN : topInt oN (pullback (twistedWeylMap P₀).val (twistedWeyl_smooth P₀)
      (C.reps.map oddCharacter).prod) ≠ 0 := by
    intro h0
    have h2 := (congrArg (topInt oN) hΨ).symm.trans h0
    rw [LinearMap.map_smul, hκ, smul_eq_mul] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact hε h
    rcases mul_eq_zero.mp h with h | h
    · exact hκ0 h
    have h1 : a * topInt oF (jacClass P₀ C) =
        w * topInt oX (coverCharacter P₀ C.datum.even - coverCharacter P₀ C.datum.odd) :=
      (LinearMap.map_smul (topInt oF) a _).symm.trans ((congrArg (topInt oF) hJ).trans
        (hE _ hδpure))
    exact mul_ne_zero hw (PointConstruction.topInt_coverCharacter_sub_ne_zero H _ _ hdim oX)
      (h1.symm.trans ((congrArg (a * ·) h).trans (mul_zero a)))
  -- the pullback of the product is concentrated in the top degree
  have hchΔpure : IsPureDeg dF (reCl ((chF P₀ (weylElt P₀) : Subring.center RF) : RF)) :=
    fun k hk => PointConstruction.reCl_chF_weylElt_apply_of_ne H hk
  have hJpure : IsPureDeg (dF + finrank ℝ pointSpace.E) (jacClass P₀ C) :=
    IsPureDeg.of_smul ha (IsPureDeg.congr hJ
      (hchΔpure.mul (hδpure.pullback (flagToSpace P₀) (flagToSpace_smooth P₀))))
  have hd : dT + (dF + finrank ℝ pointSpace.E) = finrank ℝ (pointPresentation H).group.E := by
    have h1 := flagTorus_finrank P₀
    rw [Module.finrank_prod] at h1
    rw [pointE_finrank]
    omega
  have hΨpure : IsPureDeg (finrank ℝ (pointPresentation H).group.E) (pullback (twistedWeylMap P₀).val
      (twistedWeyl_smooth P₀) (C.reps.map oddCharacter).prod) :=
    IsPureDeg.deg_eq hd (IsPureDeg.congr hΨ ((((isPureDeg_of dT tcl).pullback Prod.snd
      (snd_smooth P₀)).mul (hJpure.pullback Prod.fst (fst_smooth P₀))).smul ε))
  -- transfer to `H`
  have hpure : IsPureDeg (finrank ℝ (pointPresentation H).group.E) (C.reps.map oddCharacter).prod := fun m hm =>
    oddProduct_component_eq_zero_of_pullback (H := H) (twistedWeylMap P₀).val
      (twistedWeyl_smooth P₀) oN
      (fun u hu => topInt_pullback_twistedWeyl_ne_zero P₀ oN hu) C.reps m (hΨpure m hm)
  have htop : topInt (CartanDetection.oG P₀) (C.reps.map oddCharacter).prod ≠ 0 := by
    intro h0
    have hz : (C.reps.map oddCharacter).prod (finrank ℝ (pointPresentation H).group.E) = 0 :=
      classIntegral_injective (CartanDetection.oG P₀) (h0.trans (LinearMap.map_zero _).symm)
    have hP0 : (C.reps.map oddCharacter).prod = 0 :=
      hpure.eq_of.trans ((congrArg (DirectSum.of _ _) hz).trans (AddMonoidHom.map_zero _))
    exact hN ((congrArg (fun x => topInt oN (pullback (twistedWeylMap P₀).val
      (twistedWeyl_smooth P₀) x)) hP0).trans
      ((congrArg (topInt oN) (LinearMap.map_zero _)).trans (LinearMap.map_zero _)))
  obtain ⟨c, u, hc, hu, he⟩ := exists_unitTopClass_of_topInt_ne_zero (CartanDetection.oG P₀)
    hpure htop
  refine ⟨c⁻¹, u, inv_ne_zero hc, hu, ?_⟩
  exact ((one_smul ℝ _).symm.trans (congrArg (· • _) (inv_mul_cancel₀ hc).symm)).trans
    ((mul_smul _ _ _).trans (congrArg _ he.symm))

/-- **The orientation identity for fundamental data on the ambient torus of the point.** -/
theorem orientation_of_pointFundamental
    (d : FundamentalData (pointPresentation H).group (ambientTorus (pointPresentation H))
      (ambientChamberPoint (pointPresentation H))) :
    FundamentalOrientationIdentity (List.ofFn d.rep) := by
  obtain ⟨C, hC, hcount, hdim⟩ := PointConstruction.exists_pointConstruction H d
  have h := orientation_of_construction H C hcount hdim
  rwa [hC] at h

end OrientationAssembly

end CartanDetection

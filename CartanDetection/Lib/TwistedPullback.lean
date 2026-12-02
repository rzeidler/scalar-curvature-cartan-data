module
public import CartanDetection.Lib.OddChernCalculus
public import CartanDetection.Lib.WeylRegular
public import CartanDetection.CharacterClasses

/-! The twisted Weyl pullback of an odd character (first half of the vault's single-character
claim): `Ψ(gT,t) = (g t g⁻¹)(g σ(g)⁻¹)`, so by primitivity
`Ψ^* ch^odd(ρ) = κ^* ch^odd(ρ) + p₁^* π^* c^* ch^odd(ρ)` with `κ(gT,t) = g t g⁻¹`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

/-- The charts of the isotropy torus as an embedded Lie subgroup. -/
instance torusCharts : ChartedSpace (WeylBlock.torusModel P) (TK P) :=
  (WeylBlock.torusData P).chartedSpace

instance torusLieGroup : LieGroup (model (WeylBlock.torusModel P)) ∞ (TK P) :=
  (WeylBlock.torusData P).lieGroup

/-- The model of `G/T_K × T_K`. -/
abbrev flagTorusModel :=
  (model (FlagManifold.E P)).prod (model (WeylBlock.torusModel P))

theorem quotient_submersion :
    IsSubmersion (model P.group.E) (model (FlagManifold.E P)) ∞
      (QuotientGroup.mk : P.group.G → Flag P) :=
  Subgroup.isSubmersion_quotientMk (I := model P.group.E) (FlagManifold.closedTorus P)

theorem twistedWeyl_smooth :
    ContMDiff (flagTorusModel P) (model P.group.E) ∞ (twistedWeylMap P).val :=
  twistedWeylMap_smooth P

/-- The projection `G/T_K → X`. -/
def flagToSpace (a : Flag P) : X.M := P.proj a.out

theorem flagToSpace_mk (g : P.group.G) : flagToSpace P (QuotientGroup.mk g) = P.proj g := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (isotropyTorus P) g
  change P.proj (QuotientGroup.mk g : Flag P).out = _
  rw [hs]
  apply (P.fiber _ _).mpr
  have : (g * (s : P.group.G))⁻¹ * g = (s : P.group.G)⁻¹ := by group
  rw [this, map_inv, isotropyTorus_fixed P s]

theorem flagToSpace_smooth :
    ContMDiff (model (FlagManifold.E P)) (model X.E) ∞ (flagToSpace P) := by
  refine ((quotient_submersion P).contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_
  have he : flagToSpace P ∘ QuotientGroup.mk = P.proj := funext (flagToSpace_mk P)
  rw [he]
  exact P.projSmooth

/-- The conjugation family `κ(gT,t) = g t g⁻¹`. -/
def conjFamily (p : Flag P × TK P) : P.group.G := p.1.out * (p.2 : P.group.G) * p.1.out⁻¹

theorem conjFamily_mk (g : P.group.G) (t : TK P) :
    conjFamily P (QuotientGroup.mk g, t) = g * (t : P.group.G) * g⁻¹ := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (isotropyTorus P) g
  change (QuotientGroup.mk g : Flag P).out * _ * (QuotientGroup.mk g : Flag P).out⁻¹ = _
  rw [hs, mul_inv_rev, mul_assoc g, (isotropyTorus_comm P s t).eq, ← mul_assoc]
  group

theorem conjFamily_smooth : ContMDiff (flagTorusModel P) (model P.group.E) ∞ (conjFamily P) := by
  refine (((quotient_submersion P).prodMap Manifold.IsSubmersion.id).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).1 ?_
  have he : conjFamily P ∘ Prod.map QuotientGroup.mk id =
      fun p : P.group.G × TK P => p.1 * (p.2 : P.group.G) * p.1⁻¹ :=
    funext fun p => conjFamily_mk P _ _
  rw [he]
  exact (contMDiff_fst.mul ((WeylBlock.torusData P).contMDiff_subtypeVal.comp contMDiff_snd)).mul
    contMDiff_fst.inv

theorem fst_smooth : ContMDiff (flagTorusModel P) (model (FlagManifold.E P)) ∞
    (Prod.fst : Flag P × TK P → Flag P) := contMDiff_fst

theorem snd_smooth : ContMDiff (flagTorusModel P) (model (WeylBlock.torusModel P)) ∞
    (Prod.snd : Flag P × TK P → TK P) := contMDiff_snd

/-- The Cartan map on the flag factor: `(gT,t) ↦ g σ(g)⁻¹`. -/
def cartanFamily (p : Flag P × TK P) : P.group.G := (cartanMap P).val (flagToSpace P p.1)

theorem cartanFamily_smooth : ContMDiff (flagTorusModel P) (model P.group.E) ∞ (cartanFamily P) :=
  (cartanMap_smooth P).comp ((flagToSpace_smooth P).comp (fst_smooth P))

theorem twistedWeyl_eq_mul (p : Flag P × TK P) :
    (twistedWeylMap P).val p = conjFamily P p * cartanFamily P p := by
  obtain ⟨a, t⟩ := p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  rw [(twistedWeylMap P).prop, conjFamily_mk, cartanFamily]
  change _ = _ * (cartanMap P).val (flagToSpace P (QuotientGroup.mk g))
  rw [flagToSpace_mk, (cartanMap P).prop]
  group

theorem pullback_congr {E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {f g : M₁ → M₂} (h : f = g) (hf : ContMDiff I₁ I₂ ∞ f) (hg : ContMDiff I₁ I₂ ∞ g)
    (c : deRhamAlgebra I₂ M₂) : pullback f hf c = pullback g hg c := by
  subst h
  rfl

/-- The twisted Weyl pullback of an odd character splits into the conjugation part and the part
pulled back from `X`. -/
theorem pullback_twistedWeyl_oddCharacter (ρ : UnitaryRep P.group) :
    pullback (twistedWeylMap P).val (twistedWeyl_smooth P) (oddCharacter ρ) =
      pullback (conjFamily P) (conjFamily_smooth P) (oddCharacter ρ) +
        pullback Prod.fst (fst_smooth P) (pullback (flagToSpace P) (flagToSpace_smooth P)
          (cartanPullback P (oddCharacter ρ))) := by
  have he : (twistedWeylMap P).val = fun p => conjFamily P p * cartanFamily P p :=
    funext (twistedWeyl_eq_mul P)
  have h := pullback_mul_oddCharacter ρ (conjFamily P) (cartanFamily P) (conjFamily_smooth P)
    (cartanFamily_smooth P)
  have h1 := pullback_comp (cartanMap P).val (cartanMap_smooth P) (flagToSpace P ∘ Prod.fst)
    ((flagToSpace_smooth P).comp (fst_smooth P)) (oddCharacter ρ)
  have h2 := pullback_comp (flagToSpace P) (flagToSpace_smooth P)
    (Prod.fst : Flag P × TK P → Flag P) (fst_smooth P)
    (pullback (cartanMap P).val (cartanMap_smooth P) (oddCharacter ρ))
  exact (pullback_congr he _ _ _).trans (h.trans (congrArg _ (h1.trans h2)))

end CartanDetection

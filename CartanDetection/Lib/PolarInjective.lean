module
public import CartanDetection.Lib.RegularFlat
public import CartanDetection.Lib.RegularBox
public import CartanDetection.Lib.WallImages

/-! Local injectivity in both variables of the unrestricted polar map. We
choose representatives only for two points at a time using openness of the
quotient map; this does not require a global section. -/
@[expose] public section
noncomputable section
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie Set Filter
open scoped Manifold ContDiff Topology
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "L" => LeftInvariantDerivation (model U.E) U.G
local notation "α" => radialDirections U s

private theorem flat_exp_image : expV U '' (α : Set U.E) = lieExp '' (radialSpace U s : Set L) := by
  ext g; constructor
  · rintro ⟨v,hv,rfl⟩; exact ⟨_,flat_lie_mem U s ⟨v,hv⟩,flat_lie_exp U s ⟨v,hv⟩⟩
  · rintro ⟨v,hv,rfl⟩; let x : α := ⟨tangentCoords U v,⟨v,hv,rfl⟩⟩
    refine ⟨x.val,x.prop,(flat_lie_exp U s x).symm.trans ?_⟩; exact congrArg lieExp ((tangentCoords U).symm_apply_apply v)

theorem angularKernel_eq : angularKernel U s α = relativeCentralizer U (fixed U s) (lieExp '' (radialSpace U s : Set L)) := by
  unfold angularKernel; rw [flat_exp_image]

theorem angular_mem_iff (k : fixed U s) : k ∈ angularKernel U s α ↔ k.val ∈ Subgroup.centralizer (radialTorus U s : Set U.G) := by
  rw [angularKernel_eq,← (radialTorus_isTorus U s).image_lieExp_lieSubalgebraOfSubgroup (I := model U.E)]
  change _ ↔ _ ∈ Subgroup.centralizer (lieExp '' ((lieSubalgebraOfSubgroup (I := model U.E) (radialTorus U s)).toSubmodule : Set L)); rw [lie_radialTorus]; rfl

private theorem double_as_square (x : α) : doubleExp U s x = expV U x.val * expV U x.val := by
  rw [← flat_lie_exp U s x]; simpa only [one_add_one_eq_two,one_smul] using lieExp_add_smul (flatInTorus U s x).val 1 1

private theorem polar_conjugacy (k m : fixed U s) (v w : α) (he : polar U s α (k,v) = polar U s α (m,w)) :
    (m⁻¹*k).val * doubleExp U s v * (m⁻¹*k).val⁻¹ = doubleExp U s w := by
  have hσ (v : α) : s (expV U v.val) = (expV U v.val)⁻¹ := by
    rw [← flat_lie_exp U s v,map_lieExp,(radialSpace_maximal U s).prop.1 _ (flat_lie_mem U s v),lieExp_neg]
  rw [(polarData U s α).prop,(polarData U s α).prop,coset_eq_iff] at he
  rw [map_mul,map_mul,hσ,hσ,show s k.val = k.val from k.prop,show s m.val = m.val from m.prop] at he
  rw [double_as_square,double_as_square,Subgroup.coe_mul,Subgroup.coe_inv]
  calc
    _ = m.val⁻¹ * (k.val * expV U v.val * (k.val * (expV U v.val)⁻¹)⁻¹) * m.val := by group
    _ = _ := by rw [he]; group

private theorem common_nhds {A : Type*} [TopologicalSpace A] (a : A) {p : A → A → Prop}
    (h : ∀ᶠ z : A × A in 𝓝 (a,a), p z.1 z.2) : ∃ V ∈ 𝓝 a, ∀ v ∈ V, ∀ w ∈ V, p v w := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  exact ⟨V ∩ W,inter_mem hV hW,fun v hv w hw => @h (v,w) ⟨hv.1,hw.2⟩⟩

private theorem double_locally_inj (x : α) : ∃ V ∈ 𝓝 x, InjOn (doubleExp U s) V := by
  let j := (lieSubalgebraOfSubgroup (I := model U.E) (ambientTorus U s)).toSubmodule.subtype.comp (flatInTorus U s)
  let f (p : α × α) := (2:ℝ) • j (p.1-p.2)
  have hc : Continuous f := (continuous_const (y := (2:ℝ))).smul (j.continuous_of_finiteDimensional.comp (continuous_fst.sub continuous_snd))
  have h := hc.tendsto' (x,x) 0 (by simp [f])
  obtain ⟨V,hV,hlog⟩ := common_nhds x (p := fun v w => lieLog (lieExp (f (v,w))) = f (v,w)) (h.eventually (eventually_lieLog_lieExp (I := model U.E) (G := U.G)))
  refine ⟨V,hV,fun v hv w hw he => ?_⟩
  have ht := hlog v hv w hw
  have hbr : ⁅(2:ℝ) • j v,-((2:ℝ) • j w)⁆ = 0 := by
    rw [lie_neg,smul_lie,lie_smul,show ⁅j v,j w⁆ = 0 from (radialSpace_maximal U s).prop.2 _ (flat_lie_mem U s v) _ (flat_lie_mem U s w),smul_zero,smul_zero,neg_zero]
  have hz : lieExp (f (v,w)) = 1 := by
    change lieExp ((2:ℝ) • j (v-w)) = 1; rw [map_sub,smul_sub,sub_eq_add_neg,lieExp_add_of_lie_eq_zero hbr,lieExp_neg]
    change doubleExp U s v * (doubleExp U s w)⁻¹ = 1; rw [he,mul_inv_cancel]
  change lieLog (lieExp (f (v,w))) = f (v,w) at ht
  rw [hz,lieLog_one] at ht
  have hj := (smul_eq_zero.mp ht.symm).resolve_left (by norm_num : (2:ℝ) ≠ 0)
  have hj' : flatInTorus U s (v-w) = 0 := Subtype.ext hj
  exact sub_eq_zero.mp (flatInTorus_injective U s (hj'.trans (map_zero _).symm))

theorem polar_locally_inj (g : Angular U s α) (x : α) (hx : OffWalls U s x) :
    ∃ V ∈ 𝓝 (g,x), InjOn (polar U s α) V := by
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨A,hA,hinj⟩ := double_locally_inj U s x
  let f (p : fixed U s × fixed U s) := (p.2⁻¹*p.1).val
  have hc : Continuous f := continuous_subtype_val.comp (continuous_snd.inv.mul continuous_fst)
  obtain ⟨V,hV,hC⟩ := common_nhds k (p := fun l m => f (l,m) ∈ Subgroup.normalizer (radialTorus U s : Set U.G) → f (l,m) ∈ Subgroup.centralizer (radialTorus U s : Set U.G)) ((hc.tendsto' (k,k) 1 (by simp [f])).eventually (eventually_centralizes U s))
  let q : fixed U s → Angular U s α := QuotientGroup.mk
  refine ⟨(q '' V) ×ˢ (A ∩ {v | OffWalls U s v}),?_,?_⟩
  · exact prod_mem_nhds ((QuotientGroup.isOpenQuotientMap_mk (N := angularKernel U s α) |>.isOpenMap).image_mem_nhds hV) (inter_mem hA ((offWalls_open U s).mem_nhds hx))
  · rintro ⟨_,v⟩ ⟨⟨l,hl,rfl⟩,hA₁,h₁⟩ ⟨_,w⟩ ⟨⟨m,hm,rfl⟩,hA₂,h₂⟩ he
    have e := polar_conjugacy U s l m v w he
    have hmem := hC l hl m hm (regular_conjugator_normalizes U s _ h₁ h₂ e)
    have hq : q m = q l := QuotientGroup.eq.mpr ((angular_mem_iff U s _).mpr hmem)
    have hd : doubleExp U s v ∈ radialTorus U s := by
      apply lieExp_mem_of_mem_lieSubalgebraOfSubgroup (radialTorus_isTorus U s).isClosed
      change _ ∈ (lieSubalgebraOfSubgroup (I := model U.E) (radialTorus U s)).toSubmodule
      rw [lie_radialTorus]; exact (radialSpace U s).smul_mem _ (flat_lie_mem U s v)
    have comm := Subgroup.mem_centralizer_iff.mp hmem _ hd
    change doubleExp U s v * (m⁻¹*l).val = _ at comm
    rw [← comm,mul_inv_cancel_right] at e
    exact Prod.ext hq.symm (hinj hA₁ hA₂ e)

end CartanDetection.Helgason

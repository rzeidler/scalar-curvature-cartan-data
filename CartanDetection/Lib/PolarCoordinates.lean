module
public import CartanDetection.Lib.TangentExp
public import CartanDetection.Lib.PolarLifting
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.Exponential.Smoothness

/-! The polar map into the quotient by the full fixed subgroup. Its angular
space is itself a quotient, so the joint map must descend before one can use a
lift of the angular coset to contract a loop. No angular representative is
chosen continuously. -/
@[expose] public section
noncomputable section
open Set Manifold TauCeti
open scoped Manifold ContDiff
namespace CartanDetection.Helgason
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
variable (U : CompactLie) (σ : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
    (a : Submodule ℝ U.E)

abbrev fixed := σ.toMonoidHom.eqLocus (MonoidHom.id _)

abbrev expV : U.E → U.G := mulInvariantExp (I := model U.E) (G := U.G)

/-- Centralizer, inside the full fixed group, of the exponentiated radial space. -/
def angularKernel : Subgroup (fixed U σ) :=
  (Subgroup.centralizer (expV U '' a)).comap (fixed U σ).subtype

abbrev Angular := (fixed U σ) ⧸ angularKernel U σ a
abbrev Origin := (QuotientGroup.mk (1 : U.G) : U.G ⧸ fixed U σ)

instance : CompactSpace (fixed U σ) :=
  isCompact_iff_compactSpace.mp (isClosed_eq σ.contMDiff_toFun.continuous continuous_id).isCompact

instance : T2Space (Angular U σ a) := by
  have : IsClosed ((angularKernel U σ a) : Set (fixed U σ)) :=
    (Set.isClosed_centralizer _).preimage continuous_subtype_val
  infer_instance

/-- The jointly continuous polar map `[k],H ↦ k exp(H) K`. -/
def polarData : {P : C(Angular U σ a × a, U.G ⧸ fixed U σ) //
    ∀ (k : fixed U σ) (v : a), P (k,v) = QuotientGroup.mk (k.val * expV U v.val)} := by
  let f (z : Angular U σ a × a) : U.G ⧸ fixed U σ :=
    QuotientGroup.mk (z.1.out.val * expV U z.2.val)
  have eval (k : fixed U σ) (v : a) : f (k,v) = QuotientGroup.mk (k.val * expV U v.val) := by
    obtain ⟨m,hm⟩ := QuotientGroup.mk_out_eq_mul (angularKernel U σ a) k
    change QuotientGroup.mk (((QuotientGroup.mk k : Angular U σ a).out : U.G) * expV U v.val) = _
    have comm : expV U v.val * m.val.val = m.val.val * expV U v.val :=
      Subgroup.mem_centralizer_iff.mp m.prop _ ⟨_,v.prop,rfl⟩
    rw [hm,Subgroup.coe_mul,mul_assoc,← comm,← mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ m.val.prop
  refine ⟨⟨f,?_⟩,eval⟩
  apply ((QuotientGroup.isOpenQuotientMap_mk (N := angularKernel U σ a)).prodMap
    (IsOpenQuotientMap.id (X := a))).continuous_comp_iff.mp
  change Continuous (fun z : fixed U σ × a => f (z.1,z.2))
  simp_rw [eval]
  exact QuotientGroup.continuous_mk.comp ((continuous_subtype_val.comp continuous_fst).mul
    ((contMDiff_mulInvariantExp (I := model U.E) (G := U.G)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))

abbrev polar := (polarData U σ a).val

theorem polar_eq_origin (k : Angular U σ a) (v : a) :
    polar U σ a (k,v) = Origin U σ ↔ σ (expV U v.val) = expV U v.val := by
  change (QuotientGroup.mk (k.out.val * expV U v.val) : U.G ⧸ fixed U σ) = QuotientGroup.mk 1 ↔ _
  rw [eq_comm,QuotientGroup.eq,inv_one,one_mul]
  exact (fixed U σ).mul_mem_cancel_left k.out.prop

/-- Doubling the radial coordinate of any parameter over the origin gives an
actual period in `U`, not merely an element of the isotropy subgroup. -/
theorem polar_double_period (neg : ∀ v : a, mfderiv (model U.E) (model U.E) σ 1 v.val = -v.val)
    (k : Angular U σ a) (v : a) (h : polar U σ a (k,v) = Origin U σ) :
    expV U ((2 : ℝ) • v.val) = 1 := by
  have hσ := map_tangentExp U σ v.val
  rw [neg v] at hσ
  have hinv := (mulInvariantExp_neg (I := model U.E) (G := U.G) v.val).symm.trans
    (hσ.symm.trans ((polar_eq_origin U σ a k v).mp h))
  have hadd := mulInvariantExp_add_smul (I := model U.E) (G := U.G) v.val 1 1
  change expV U (((1 : ℝ)+1) • v.val) = expV U ((1 : ℝ) • v.val) * expV U ((1 : ℝ) • v.val) at hadd
  have hadd' : expV U ((2 : ℝ) • v.val) = expV U v.val * expV U v.val := by
    simpa only [one_add_one_eq_two,one_smul] using hadd
  exact hadd'.trans ((congrArg (expV U v.val * ·) hinv.symm).trans (mul_inv_cancel _))

end CartanDetection.Helgason

module
public import CartanDetection.Lib.MetricBlock
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Diagonalize the prescribed metric relative to a reference metric. All
spectral data below are algebraic; the auxiliary norm built from the reference
form does not change the topology of any of the Lie groups in the presentation. -/
@[expose] public section
noncomputable section
namespace CartanDetection.MetricExtension
open Module Submodule LinearMap
section Forms
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable (B C : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (hp : ∀ x : V, x ≠ 0 → 0 < B x x)
    (cs : C.IsSymm) (cp : ∀ x : V, x ≠ 0 → 0 < C x x)

include hp in
theorem positive_nondegenerate : B.Nondegenerate := by
  constructor <;> intro x hx <;> by_contra hn <;> exact (hp x hn).ne' (hx x)

def comparison := (B.toDual (positive_nondegenerate B hp)).symm.toLinearMap.comp C

theorem comparison_spec (x y : V) : B (comparison B C hp x) y = C x y :=
  DFunLike.congr_fun ((B.toDual (positive_nondegenerate B hp)).apply_symm_apply (C x)) y

include hs cs cp in
theorem eigenbasis : ∃ (b : Basis (Fin (finrank ℝ V)) ℝ V) (a : Fin (finrank ℝ V) → ℝ),
    ∀ i, comparison B C hp (b i) = a i • b i ∧ 0 < a i := by
  letI core : InnerProductSpace.Core ℝ V := {
    inner := fun x y => B x y
    conj_inner_symm := fun x y => hs.eq y x
    re_inner_nonneg := fun x => by
      by_cases h : x = 0
      · simp [h]
      · exact (hp x h).le
    add_left := fun x y z => LinearMap.congr_fun (B.map_add x y) z
    smul_left := fun x y a => LinearMap.congr_fun (B.map_smul a x) y
    definite := fun x hx => by by_contra h; exact (hp x h).ne' hx }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let A := comparison B C hp
  have hA : A.IsSymmetric := fun x y => (comparison_spec B C hp x y).trans ((cs.eq x y).trans
    (((comparison_spec B C hp y x).symm).trans (hs.eq _ _)))
  let b := (hA.eigenvectorBasis rfl).toBasis
  let a := hA.eigenvalues rfl
  refine ⟨b,a,fun i => ⟨hA.apply_eigenvectorBasis rfl i,?_⟩⟩
  have he := comparison_spec B C hp (b i) (b i)
  change B (A (b i)) (b i) = _ at he
  rw [show A (b i) = a i • b i from hA.apply_eigenvectorBasis rfl i,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  exact pos_of_mul_pos_left (he.symm ▸ cp _ (b.ne_zero i)) (hp _ (b.ne_zero i)).le
end Forms

variable {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x : L, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L)
    (S : L →ₗ⁅ℝ⁆ L) (inv : Function.Involutive S) (hS : ∀ x y, B (S x) (S y) = B x y)

abbrev pSpace := minus S

def isotropyDer (k : L) (hk : k ∈ plus S) : Module.End ℝ (pSpace S) :=
  ((LieAlgebra.ad ℝ L k).comp (pSpace S).subtype).codRestrict _ fun x => by
    apply (mem_minus S).mpr; change S ⁅k,x.val⁆ = _; rw [LieHom.map_lie,(mem_plus S).mp hk,(mem_minus S).mp x.prop,lie_neg]; rfl

include hs hi inv hS in
theorem proj_eigenblock (C : LinearMap.BilinForm ℝ (pSpace S)) (cs : C.IsSymm)
    (hc : ∀ k (hk : k ∈ plus S) (x y : pSpace S), C (isotropyDer S k hk x) y = -C x (isotropyDer S k hk y))
    (c₀ : ℝ) :
    let p := pSpace S; let Bp := B.restrict p; let hpp := fun (x : p) (h : x ≠ 0) => hp x.val (fun e => h (Subtype.ext e))
    let A := comparison Bp C hpp
    ∃ T : Module.End ℝ L, (∀ x y : L, T ⁅x,y⁆ = ⁅x,T y⁆) ∧
      (∀ x y, B (T x) y = B x (T y)) ∧ (∀ x, 0 ≤ B (T x) x) ∧
      ∀ (μ : ℝ) (x : p), A x = μ • x → T x = if μ = c₀ then (x:L) else 0 := by
  classical
  let p := pSpace S
  let Bp := B.restrict p
  have hpp (x : p) (h : x ≠ 0) := hp x.val (fun e => h (Subtype.ext e))
  let A := comparison Bp C hpp
  have hA (x y : p) : Bp (A x) y = Bp x (A y) := (comparison_spec Bp C hpp x y).trans ((cs.eq _ _).trans ((comparison_spec Bp C hpp y x).symm.trans (hs.eq _ _)))
  have comm (k : L) (hk : k ∈ plus S) (x : p) : A (isotropyDer S k hk x) = isotropyDer S k hk (A x) := by
    apply (Bp.toDual (positive_nondegenerate Bp hpp)).injective; ext y
    exact (comparison_spec Bp C hpp _ _).trans ((hc _ hk x y).trans ((congrArg Neg.neg (comparison_spec Bp C hpp x _).symm).trans (hi k (A x).val y.val).symm))
  let W := Module.End.eigenspace A c₀
  let V := Bp.orthogonal W
  let W' := W.map p.subtype
  let V' := V.map p.subtype
  have hdec : W' ⊔ V' = p := by
    have h : IsCompl W V := Bp.isCompl_orthogonal_of_restrict_nondegenerate (show Bp.IsSymm from ⟨fun x y => hs.eq _ _⟩).isRefl
      (positive_nondegenerate _ (fun x hn => hpp x.val (fun he => hn (Subtype.ext he))))
    rw [← Submodule.map_sup,h.sup_eq_top,Submodule.map_top,Submodule.range_subtype]
  have hW : W' ≤ p := by rintro _ ⟨y,_,rfl⟩; exact y.prop
  have hV : V' ≤ p := by rintro _ ⟨y,_,rfl⟩; exact y.prop
  have hkW (k) (hk : k ∈ plus S) (x : p) (hx : x ∈ W) : isotropyDer S k hk x ∈ W := by
    apply Module.End.mem_eigenspace_iff.mpr; rw [comm,Module.End.mem_eigenspace_iff.mp hx,map_smul]
  have kW (k) (hk : k ∈ plus S) (w) (hw : w ∈ W') : ⁅k,w⁆ ∈ W' := by obtain ⟨x,hx,rfl⟩ := hw; exact ⟨_,hkW k hk x hx,rfl⟩
  have kV (k) (hk : k ∈ plus S) (w) (hw : w ∈ V') : ⁅k,w⁆ ∈ V' := by
    obtain ⟨x,hx,rfl⟩ := hw; refine ⟨isotropyDer S k hk x,?_,rfl⟩; intro z hz
    have h := hi k z.val x.val; change Bp (isotropyDer S k hk z) x = -Bp z (isotropyDer S k hk x) at h
    rw [hx _ (hkW k hk z hz)] at h; linarith
  have orth (w) (hw : w ∈ W') (v) (hv : v ∈ V') : B w v = 0 := by obtain ⟨x,hx,rfl⟩ := hw; obtain ⟨z,hz,rfl⟩ := hv; exact hz x hx
  obtain ⟨I,hWI,hIK,hI⟩ := exists_block S inv hdec hW kW (fun _ hw _ hv => mixed_bracket B hp hi S hW hV orth kV hw hv)
  let T := I.projection _ (orthCompl B hs hp I)
  have he (x y : L) : B (T x) y = B (T x) (T y) := by
    have hy := Submodule.sub_projection_mem (orthCompl B hs hp I) y
    have hz := hy (T x) (Submodule.projection_apply_mem _ x)
    change B (T x) (y-T y) = 0 at hz; rwa [map_sub,sub_eq_zero] at hz
  refine ⟨T,project_bracket B hs hp hi I hI,fun x y => (he x y).trans ((hs.eq _ _).trans ((he y x).symm.trans (hs.eq _ _))),fun x => ?_,?_⟩
  · rw [he]; by_cases h : T x = 0
    · simp [h]
    · exact (hp _ h).le
  intro μ x hμ
  by_cases h : μ = c₀
  · subst μ; rw [if_pos rfl]; exact projection_apply_of_mem_left _ (hWI ⟨x,Module.End.mem_eigenspace_iff.mpr hμ,rfl⟩)
  · rw [if_neg h]; apply (projection_apply_eq_zero_iff _).mpr
    have hx : x ∈ V := by
      intro w hw; have he := hA w x
      rw [Module.End.mem_eigenspace_iff.mp hw,hμ,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at he
      exact (mul_eq_mul_right_iff.mp he).resolve_left (Ne.symm h)
    intro z hz; obtain ⟨w,hw,k,hk,rfl⟩ := mem_sup.mp (hIK hz)
    rw [map_add,LinearMap.add_apply,show B w x.val = 0 from orth _ hw _ ⟨x,hx,rfl⟩,plus_orth_minus B S hS hk x.prop,add_zero]

end CartanDetection.MetricExtension

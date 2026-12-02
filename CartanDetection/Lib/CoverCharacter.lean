module
public import CartanDetection.Lib.Associated
public import CartanDetection.Lib.ChernCharacter
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Topology.Algebra.Module.Submodule

/-! The rational character for a representation of a double cover. On a central-sign
summand W the tensor square descends to K. Its ordinary character is the square of
the covering character: both correspond to the invariant series (tr exp A)².
Over ℚ this determines the latter degree by degree, with constant term dim W. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
open CategoryTheory MonoidalCategory
namespace CartanDetection
namespace CoverData
variable {X : SymmetricSpace} {P : Presentation X} (C : CoverData P)
variable (W : UnitaryRep C.H) (s : ℂ)

abbrev part := Module.End.eigenspace (W.act C.z).toLinearMap s

theorem actsOnPart (g : C.H.G) (x : W.V) (hx : x ∈ C.part W s) :
    W.act g x ∈ C.part W s := by
  have h := ((C.z_central g).map W.act).eq
  apply Module.End.mem_eigenspace_iff.mpr
  change W.act C.z (W.act g x) = _
  rw [show W.act C.z (W.act g x) = W.act g (W.act C.z x) from DFunLike.congr_fun h x,
    show W.act C.z x = s • x from Module.End.mem_eigenspace_iff.mp hx, map_smul]

def partAction : C.H.G →* (C.part W s →L[ℂ] C.part W s) where
  toFun g := (W.act g).restrict (C.actsOnPart W s g)
  map_one' := by ext x; change W.act 1 _ = _; rw [map_one]; rfl
  map_mul' g h := by ext x; change W.act (g*h) _ = _; rw [map_mul]; rfl

theorem continuous_partAction : Continuous (C.partAction W s) := by
  let E := C.part W s
  have h : Continuous (fun g => E.orthogonalProjectionOnto ∘L W.act g ∘L E.subtypeL) :=
    continuous_const.clm_comp (W.smooth.continuous.clm_comp continuous_const)
  apply h.congr
  intro g
  apply ContinuousLinearMap.ext
  intro x
  exact E.orthogonalProjectionOnto_mem_subspace_eq_self (C.partAction W s g x)

abbrev squareSpace := (C.part W s) ⊗[ℂ] (C.part W s)

def squareAction : C.H.G →* (C.squareSpace W s →L[ℂ] C.squareSpace W s) where
  toFun g := TensorProduct.mapL (C.partAction W s g) (C.partAction W s g)
  map_one' := by rw [map_one]; exact TensorProduct.mapL_id_id
  map_mul' g h := by rw [map_mul, TensorProduct.mapL_mul]

theorem continuous_tensor_square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Continuous (fun f : E →L[ℂ] E => TensorProduct.mapL f f) := by
  let l : (E →L[ℂ] E) →ₗ[ℂ] ((E ⊗[ℂ] E) →L[ℂ] (E ⊗[ℂ] E)) :=
    { toFun f := TensorProduct.mapL f 1
      map_add' := fun _ _ => TensorProduct.mapL_add_left ..
      map_smul' := fun _ _ => TensorProduct.mapL_smul_left .. }
  let r : (E →L[ℂ] E) →ₗ[ℂ] ((E ⊗[ℂ] E) →L[ℂ] (E ⊗[ℂ] E)) :=
    { toFun f := TensorProduct.mapL 1 f
      map_add' := fun _ _ => TensorProduct.mapL_add_right ..
      map_smul' := fun _ _ => TensorProduct.mapL_smul_right .. }
  apply (l.continuous_of_finiteDimensional.clm_comp r.continuous_of_finiteDimensional).congr
  intro f
  change TensorProduct.mapL f 1 * TensorProduct.mapL 1 f = _
  rw [← TensorProduct.mapL_mul, one_mul, mul_one]

theorem continuous_squareAction : Continuous (C.squareAction W s) :=
  continuous_tensor_square.comp (C.continuous_partAction W s)

theorem mapL_scalar_square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : ℂ} (hs : s*s = 1) : TensorProduct.mapL (s • (1 : E →L[ℂ] E)) (s • (1 : E →L[ℂ] E)) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.mapL_tmul, smul_apply, one_apply_eq_self,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, hs, one_smul]

theorem squareAction_z (hs : s*s = 1) : C.squareAction W s C.z = 1 := by
  have he : C.partAction W s C.z = s • 1 := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (Module.End.mem_eigenspace_iff.mp x.prop)
  change TensorProduct.mapL _ _ = _
  rw [he]
  exact mapL_scalar_square hs

def squareCore (hs : s*s = 1) :
    VectorBundleCore ℂ X.M (C.squareSpace W s) X.M :=
  let a := C.descend (C.squareAction W s) (C.continuous_squareAction W s) (C.squareAction_z W s hs)
  P.associatedCore a.val a.prop.1

/-- Square root in the graded cohomology ring through the required dimension.
When W = 0 all components vanish, also in degree zero. Otherwise the divisor 2r
is nonzero and comes from the two terms in which one factor has degree zero. -/
def rootPiece (r : ℕ) (d : Total X.M) : (n : ℕ) → Cohomology X.M (2*n)
  | 0 => (r : ℚ) • ((cupUnit X.M) 0)
  | n+1 => ((2*(r : ℚ))⁻¹) • (d (2*(n+1)) - ∑ j : Fin n,
      (TopCat.of X.M).singularCup ℚ (λ_ QCoeff).inv (λ_ QCoeff).hom
        (2*(j.val+1)) (2*(n-j.val)) (2*(n+1)) (by omega)
        (rootPiece r d (j.val+1)) (rootPiece r d (n-j.val)))
termination_by n => n
decreasing_by all_goals omega

def signCharacter (hs : s*s = 1) : Total X.M :=
  let Z := C.squareCore W s hs
  let d := (Chern.character Z X.dim).val
  ∑ n ∈ Finset.range (X.dim/2+1), DirectSum.of _ (2*n) (rootPiece (Module.finrank ℂ (C.part W s)) d n)

end CoverData

namespace Rational

/-- The sum of the two central-sign characters, each computed in rational cohomology.
This does not assert that the representation itself descends. -/
def coverCharacter {X : SymmetricSpace} (P : Presentation X) (W : UnitaryRep (spinCover P).H) :
    Total X.M :=
  (spinCover P).signCharacter W 1 (by norm_num) + (spinCover P).signCharacter W (-1) (by norm_num)

end Rational
end CartanDetection

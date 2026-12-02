module
public import CartanDetection.Lib.Construction
public import CartanDetection.Lib.TorusProjection
public import CartanDetection.Lib.FullAction

/-! Zero representations, orthogonal direct sums and finite sums with multiplicities of
unitary representations, with their Lie characters. -/
@[expose] public section
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace CartanDetection

variable {H : CompactLie}

namespace HermitianSpace

theorem sumOp_apply {A B : HermitianSpace} (a : A.Op) (b : B.Op) (x : (A.orthSum B).V) :
    sumOp a b x = WithLp.toLp 2 (a (WithLp.ofLp x).1, b (WithLp.ofLp x).2) := rfl

/-- `sumOp` as a continuous `ℂ`-linear map of the pair of blocks. -/
def sumOpL (A B : HermitianSpace) : (A.Op × B.Op) →L[ℂ] (A.orthSum B).Op :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ A.V B.V
  (ContinuousLinearMap.compL ℂ _ _ _ e.symm.toContinuousLinearMap) ∘L
    ((ContinuousLinearMap.compL ℂ _ _ _).flip e.toContinuousLinearMap) ∘L
    ContinuousLinearMap.prodMapL ℂ A.V A.V B.V B.V

theorem sumOpL_apply (A B : HermitianSpace) (p : A.Op × B.Op) :
    sumOpL A B p = sumOp p.1 p.2 := rfl

theorem sumOp_one {A B : HermitianSpace} : sumOp (1 : A.Op) (1 : B.Op) = 1 := by
  ext x; rfl

theorem sumOp_mul {A B : HermitianSpace} (a a' : A.Op) (b b' : B.Op) :
    sumOp (a * a') (b * b') = sumOp a b * sumOp a' b' := by
  ext x; rfl

theorem sumOp_neg_one {A B : HermitianSpace} : sumOp (-1 : A.Op) (-1 : B.Op) = -1 := by
  ext x; rfl

theorem trace_sumOp {A B : HermitianSpace} (a : A.Op) (b : B.Op) :
    LinearMap.trace ℂ (A.orthSum B).V (sumOp a b).toLinearMap =
      LinearMap.trace ℂ A.V a.toLinearMap + LinearMap.trace ℂ B.V b.toLinearMap := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ A.V B.V).toLinearEquiv
  have h : (sumOp a b).toLinearMap = e.symm.conj (a.toLinearMap.prodMap b.toLinearMap) := by
    ext x; rfl
  rw [h, LinearMap.trace_conj', LinearMap.trace_prodMap']

theorem inner_sumOp {A B : HermitianSpace} {a : A.Op} {b : B.Op}
    (ha : ∀ v w : A.V, inner ℂ (a v) (a w) = inner ℂ v w)
    (hb : ∀ v w : B.V, inner ℂ (b v) (b w) = inner ℂ v w) (v w : (A.orthSum B).V) :
    inner ℂ (sumOp a b v) (sumOp a b w) = inner ℂ v w := by
  rw [sumOp_apply, sumOp_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [ha, hb]

theorem contMDiff_sumOp {A B : HermitianSpace} {f : H.G → A.Op} {g : H.G → B.Op}
    (hf : ContMDiff (model H.E) 𝓘(ℝ, A.Op) ∞ f) (hg : ContMDiff (model H.E) 𝓘(ℝ, B.Op) ∞ g) :
    ContMDiff (model H.E) 𝓘(ℝ, (A.orthSum B).Op) ∞ (fun h => sumOp (f h) (g h)) := by
  have hp : ContMDiff (model H.E) 𝓘(ℝ, A.Op × B.Op) ∞ (fun h => (f h, g h)) :=
    hf.prodMk_space hg
  have hL : ContDiff ℝ ∞ ((sumOpL A B).restrictScalars ℝ : (A.Op × B.Op) →L[ℝ] (A.orthSum B).Op) :=
    ContinuousLinearMap.contDiff _
  refine (hL.contMDiff.comp hp).congr fun h => ?_
  exact (sumOpL_apply A B (f h, g h)).symm

end HermitianSpace

open HermitianSpace

/-- The zero representation. -/
def zeroRep (H : CompactLie) : UnitaryRep H where
  V := EuclideanSpace ℂ (Fin 0)
  act := 1
  unitary _ v w := by simp
  smooth := contMDiff_const

instance (H : CompactLie) : Subsingleton (zeroRep H).V :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))

theorem zeroRep_act (z : H.G) : (zeroRep H).act z = -1 := by
  ext x
  exact Subsingleton.elim _ _

theorem lieCharacter_zeroRep (u : H.E) : lieCharacter (zeroRep H) u = 0 := by
  unfold lieCharacter
  rw [Subsingleton.elim ((zeroRep H).act _).toLinearMap 0, map_zero]

/-- The orthogonal direct sum of two unitary representations. -/
def sumRep (ρ ρ' : UnitaryRep H) : UnitaryRep H where
  V := WithLp 2 (ρ.V × ρ'.V)
  act :=
    { toFun := fun h => sumOp (A := ρ.toHermitianSpace) (B := ρ'.toHermitianSpace)
        (ρ.act h) (ρ'.act h)
      map_one' := by simp only [map_one]; exact sumOp_one
      map_mul' := fun g h => by simp only [map_mul]; exact sumOp_mul _ _ _ _ }
  unitary h v w := inner_sumOp (ρ.unitary h) (ρ'.unitary h) v w
  smooth := contMDiff_sumOp ρ.smooth ρ'.smooth

theorem sumRep_act (ρ ρ' : UnitaryRep H) (h : H.G) :
    (sumRep ρ ρ').act h = sumOp (A := ρ.toHermitianSpace) (B := ρ'.toHermitianSpace)
      (ρ.act h) (ρ'.act h) := rfl

theorem sumRep_act_eq_neg_one {ρ ρ' : UnitaryRep H} {z : H.G} (h : ρ.act z = -1)
    (h' : ρ'.act z = -1) : (sumRep ρ ρ').act z = -1 := by
  rw [sumRep_act, h, h']
  exact sumOp_neg_one

theorem lieCharacter_sumRep (ρ ρ' : UnitaryRep H) (u : H.E) :
    lieCharacter (sumRep ρ ρ') u = lieCharacter ρ u + lieCharacter ρ' u :=
  trace_sumOp (A := ρ.toHermitianSpace) (B := ρ'.toHermitianSpace) _ _

theorem repD_sumRep (ρ ρ' : UnitaryRep H) (v : H.E) :
    repD (sumRep ρ ρ') v = sumOp (A := ρ.toHermitianSpace) (B := ρ'.toHermitianSpace)
      (repD ρ v) (repD ρ' v) := by
  set A := ρ.toHermitianSpace
  set B := ρ'.toHermitianSpace
  let L₁ : A.Op →L[ℝ] (A.orthSum B).Op :=
    ((sumOpL A B).restrictScalars ℝ) ∘L ContinuousLinearMap.inl ℝ A.Op B.Op
  let L₂ : B.Op →L[ℝ] (A.orthSum B).Op :=
    ((sumOpL A B).restrictScalars ℝ) ∘L ContinuousLinearMap.inr ℝ A.Op B.Op
  have hsplit : ∀ (a : A.Op) (b : B.Op), sumOp a b = L₁ a + L₂ b := by
    intro a b
    simp only [L₁, L₂, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_restrictScalars', ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have h₁ := ρ.smooth.mdifferentiableAt (by simp) (x := 1) |>.hasMFDerivAt
  have h₂ := ρ'.smooth.mdifferentiableAt (by simp) (x := 1) |>.hasMFDerivAt
  have hs := (L₁.hasMFDerivAt.comp 1 h₁).add (L₂.hasMFDerivAt.comp 1 h₂)
  have he : (L₁ ∘ ρ.act + L₂ ∘ ρ'.act) = (sumRep ρ ρ').act := by
    funext h
    exact (hsplit _ _).symm
  rw [he] at hs
  have hd : repD (sumRep ρ ρ') =
      L₁ ∘L repD ρ + L₂ ∘L repD ρ' := hs.mfderiv
  rw [hd, hsplit]
  rfl

/-- Iterated orthogonal sum of a list of representations. -/
def listSum : List (UnitaryRep H) → UnitaryRep H
  | [] => zeroRep H
  | r :: rs => sumRep r (listSum rs)

theorem lieCharacter_listSum (rs : List (UnitaryRep H)) (u : H.E) :
    lieCharacter (listSum rs) u = (rs.map fun r => lieCharacter r u).sum := by
  induction rs with
  | nil => exact lieCharacter_zeroRep u
  | cons r rs ih => simp [listSum, lieCharacter_sumRep, ih]

theorem listSum_act_eq_neg_one (rs : List (UnitaryRep H)) {z : H.G}
    (h : ∀ r ∈ rs, r.act z = -1) : (listSum rs).act z = -1 := by
  induction rs with
  | nil => exact zeroRep_act z
  | cons r rs ih =>
    exact sumRep_act_eq_neg_one (h r (by simp)) (ih fun r hr => h r (by simp [hr]))

/-- The orthogonal sum `⊕ᵢ ρᵢ^{mᵢ}`. -/
def multiSum {ι : Type*} [Fintype ι] (ρ : ι → UnitaryRep H) (m : ι → ℕ) : UnitaryRep H :=
  listSum (Finset.univ.toList.flatMap fun i => List.replicate (m i) (ρ i))

theorem lieCharacter_multiSum {ι : Type*} [Fintype ι] (ρ : ι → UnitaryRep H) (m : ι → ℕ)
    (u : H.E) : lieCharacter (multiSum ρ m) u = ∑ i, (m i : ℂ) * lieCharacter (ρ i) u := by
  rw [multiSum, lieCharacter_listSum, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  exact Finset.sum_map_toList _ _

theorem multiSum_act_eq_neg_one {ι : Type*} [Fintype ι] (ρ : ι → UnitaryRep H) (m : ι → ℕ)
    {z : H.G} (h : ∀ i, (ρ i).act z = -1) : (multiSum ρ m).act z = -1 := by
  apply listSum_act_eq_neg_one
  intro r hr
  simp only [List.mem_flatMap, List.mem_replicate] at hr
  obtain ⟨i, -, -, rfl⟩ := hr
  exact h i

end CartanDetection

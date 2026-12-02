module
public import CartanDetection.Lib.KRootPairing
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
public import TauCeti.LinearAlgebra.RootSystem.Inversions.DominantChamber
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-! Weyl numerators for the Weyl group of `K`, and the expansion of anti-invariant exponential
sums in terms of them. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
namespace CartanDetection

open ExpAlgebra

variable {X : SymmetricSpace} {P : Presentation X}

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset
local notation "AT" => AddMonoidAlgebra ℂ (Module.Dual ℝ (torusLie P))

variable (P) in
/-- The Weyl group of `K`, acting on `Lie(T_K)^*`. -/
abbrev WK := (rootPairingK P).weylGroup

instance : Finite (WK P) := RootPairing.finite_weylGroup_of_base (rootPairingK P) (baseK P)

noncomputable instance : Fintype (WK P) := Fintype.ofFinite _

theorem coroot'_rootPairingK (i : RootIdx P) (ν : Weight P) :
    (rootPairingK P).coroot' i ν = ν (corootK (i : Weight P)) := rfl

/-- Precomposition with an automorphism permutes the coefficients. -/
theorem coeff_comapDual_comp (f : torusLie P ≃ₗ[ℝ] torusLie P) (J : AT) (ν : Weight P) :
    (comapDual f.toLinearMap J).coeff (ν ∘ₗ f.toLinearMap) = J.coeff ν := by
  have hinj : Function.Injective (f.toLinearMap.dualMap) := by
    intro a b h
    refine LinearMap.ext fun u => ?_
    have := LinearMap.congr_fun h (f.symm u)
    simpa using this
  simp only [comapDual, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective hinj J.coeff ν

/-- Every reflection of the root pairing of `K` is precomposition with a `rootReflection`. -/
theorem exists_reflection_eq_comp (i : RootIdx P) : ∃ α : Φ, ∀ ν : Weight P,
    (rootPairingK P).reflection i ν = ν ∘ₗ (rootReflection α).toLinearMap := by
  rcases rootK_pos_or_neg i.2 with h | h
  · refine ⟨⟨i, h⟩, fun ν => ?_⟩
    rw [← sub_corootK_eq_comp, RootPairing.reflection_apply, coroot'_rootPairingK]
    rfl
  · refine ⟨⟨-(i : Weight P), h⟩, fun ν => ?_⟩
    rw [← sub_corootK_eq_comp, RootPairing.reflection_apply, coroot'_rootPairingK]
    simp only [corootK_neg, map_neg, smul_neg, neg_smul, neg_neg]
    rfl

/-- Anti-invariance under the reflections in the positive roots of `K`. -/
def IsAntiK (J : AT) : Prop := ∀ α : Φ, comapDual (rootReflection α).toLinearMap J = -J

/-- Invariance under the reflections in the positive roots of `K`. -/
def IsInvK (J : AT) : Prop := ∀ α : Φ, comapDual (rootReflection α).toLinearMap J = J

theorem IsAntiK.coeff_reflection {J : AT} (hJ : IsAntiK J) (i : RootIdx P) (ν : Weight P) :
    J.coeff ((rootPairingK P).reflection i ν) = -J.coeff ν := by
  obtain ⟨α, h⟩ := exists_reflection_eq_comp i
  have := coeff_comapDual_comp (rootReflection α) J ν
  rw [hJ α, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at this
  rw [h, ← this, neg_neg]

variable (P) in
/-- The sign character of the Weyl group of `K`, as a complex number. -/
def sgnK (w : WK P) : ℂ := (((weylSign (rootPairingK P) (baseK P) w : ℤˣ) : ℤ) : ℂ)

@[simp] theorem sgnK_one : sgnK P 1 = 1 := by simp [sgnK]

theorem sgnK_mul (v w : WK P) : sgnK P (v * w) = sgnK P v * sgnK P w := by
  simp [sgnK, map_mul]

theorem sgnK_ofIdx (i : RootIdx P) : sgnK P (RootPairing.weylGroup.ofIdx _ i) = -1 := by
  simp [sgnK]

theorem sgnK_mul_self (w : WK P) : sgnK P w * sgnK P w = 1 := by
  rw [← sgnK_mul]
  simp only [sgnK, map_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem sgnK_inv (w : WK P) : sgnK P w⁻¹ = sgnK P w := by
  simp only [sgnK, map_inv, Int.units_inv_eq_self]

theorem sgnK_ne_zero (w : WK P) : sgnK P w ≠ 0 := fun h => by
  simpa [h] using sgnK_mul_self w

/-- **Anti-invariant elements are alternating under the whole Weyl group of `K`.** -/
theorem IsAntiK.coeff_smul {J : AT} (hJ : IsAntiK J) (w : WK P) (ν : Weight P) :
    J.coeff (w • ν) = sgnK P w * J.coeff ν := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction generalizing ν with
  | mem i =>
    change J.coeff (RootPairing.weylGroup.ofIdx _ i • ν) =
      sgnK P (RootPairing.weylGroup.ofIdx _ i) * _
    rw [sgnK_ofIdx, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      hJ.coeff_reflection, neg_one_mul]
  | one =>
    change J.coeff ((1 : WK P) • ν) = sgnK P 1 * _
    rw [one_smul, sgnK_one, one_mul]
  | mul x y hx hy ihx ihy =>
    change J.coeff ((⟨x, hx⟩ * ⟨y, hy⟩ : WK P) • ν) = sgnK P (⟨x, hx⟩ * ⟨y, hy⟩) * _
    rw [mul_smul, ihx, ihy, sgnK_mul, mul_assoc]

/-! ### Weyl numerators and the open chamber -/

variable (P) in
/-- The open dominant chamber of `K` (strict positivity on the simple coroots). -/
def openChamberK : Set (Weight P) := RootPairing.openDominantChamber (rootPairingK P) (baseK P)

/-- The open dominant chamber is cut out by all positive coroots. -/
theorem mem_openChamberK_iff (ν : Weight P) :
    ν ∈ openChamberK P ↔ ∀ α : Φ, 0 < ν (corootK (α : Weight P)) := by
  constructor
  · intro h α
    have hα : (α : Weight P) ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) :=
      ((mem_Phi_iff _).mp α.2).1
    have hpos : (⟨α, hα⟩ : RootIdx P) ∈ TauCeti.posRoots (rootPairingK P) (baseK P) := by
      rw [TauCeti.mem_posRoots, baseK_isPos_iff]
      exact (positiveRootsK_finite P).mem_toFinset.mp α.2
    exact RootPairing.coroot'_pos_of_mem_posRoots (rootPairingK P) (baseK P) h hpos
  · intro h
    rw [openChamberK, RootPairing.mem_openDominantChamber]
    intro i hi
    have hpos := (baseK_isPos_iff i).mp ((baseK P).isPos_of_mem_support hi)
    exact h ⟨i, (positiveRootsK_finite P).mem_toFinset.mpr hpos⟩

/-- The Weyl numerator `∑_{w ∈ W_K} sgn(w) e^{w ν}`. -/
def weylNum (ν : Weight P) : AT := ∑ w : WK P, AddMonoidAlgebra.single (w • ν) (sgnK P w)

open scoped Classical in
theorem coeff_weylNum (ν μ : Weight P) :
    (weylNum ν).coeff μ = ∑ w : WK P, if w • ν = μ then sgnK P w else 0 := by
  classical
  rw [weylNum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- An anti-invariant element vanishes on the walls of the dominant chamber. -/
theorem IsAntiK.coeff_eq_zero_of_wall {J : AT} (hJ : IsAntiK J) {lam : Weight P}
    (hd : lam ∈ RootPairing.dominantChamber (rootPairingK P) (baseK P))
    (ho : lam ∉ openChamberK P) : J.coeff lam = 0 := by
  rw [RootPairing.mem_dominantChamber] at hd
  simp only [openChamberK, RootPairing.mem_openDominantChamber, not_forall, not_lt] at ho
  obtain ⟨i, hi, hle⟩ := ho
  have h0 : (rootPairingK P).coroot' i lam = 0 := le_antisymm hle (hd i hi)
  have hfix : (rootPairingK P).reflection i lam = lam := by
    rw [RootPairing.reflection_apply, h0, zero_smul, sub_zero]
  have h := hJ.coeff_reflection i lam
  rw [hfix] at h
  have h2 : (2 : ℂ) * J.coeff lam = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- An anti-invariant element vanishes at every weight that is not `W_K`-conjugate into the open
chamber. -/
theorem IsAntiK.coeff_eq_zero_of_forall {J : AT} (hJ : IsAntiK J) {μ : Weight P}
    (h : ∀ w : WK P, w • μ ∉ openChamberK P) : J.coeff μ = 0 := by
  obtain ⟨w0, hw0⟩ :=
    RootPairing.exists_mem_dominantChamber_of_finite_weylGroup (rootPairingK P) (baseK P) μ
  have h1 := hJ.coeff_eq_zero_of_wall hw0 (h w0)
  rw [hJ.coeff_smul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sgnK_ne_zero w0)

/-- A weight of the open chamber has trivial stabiliser, and no other weight of its orbit is
dominant. -/
theorem eq_one_of_smul_mem_openChamberK {ν : Weight P} (hν : ν ∈ openChamberK P) {w : WK P}
    (hw : w • ν ∈ RootPairing.dominantChamber (rootPairingK P) (baseK P)) : w = 1 :=
  TauCeti.eq_one_of_smul_mem_dominantChamber (rootPairingK P) (baseK P) w hν hw

open scoped Classical in
/-- **Expansion of anti-invariant elements in Weyl numerators**: an element anti-invariant under
the reflections in the positive roots of `K` is the combination of the Weyl numerators of the
weights of its support lying in the open dominant chamber, with its own coefficients. -/
theorem IsAntiK.eq_sum_weylNum {J : AT} (hJ : IsAntiK J) :
    J = ∑ ν ∈ J.coeff.support.filter (· ∈ openChamberK P), J.coeff ν • weylNum ν := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
  obtain ⟨w0, hw0⟩ :=
    RootPairing.exists_mem_dominantChamber_of_finite_weylGroup (rootPairingK P) (baseK P) μ
  set lam := w0 • μ with hlamdef
  have key : ∀ ν ∈ openChamberK P,
      (weylNum ν).coeff μ = if ν = lam then sgnK P w0⁻¹ else 0 := by
    intro ν hν
    rw [coeff_weylNum, Finset.sum_eq_single w0⁻¹]
    · simp only [hlamdef, inv_smul_eq_iff]
    · intro w _ hw
      rw [ite_eq_right_iff]
      intro h
      refine absurd ?_ hw
      have h1 : (w0 * w) • ν ∈ RootPairing.dominantChamber (rootPairingK P) (baseK P) := by
        rw [mul_smul, h]
        exact hw0
      exact eq_inv_of_mul_eq_one_right (eq_one_of_smul_mem_openChamberK hν h1)
    · simp
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun ν hν => by rw [key ν (Finset.mem_filter.mp hν).2])]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  have hlam := hJ.coeff_smul w0 μ
  rw [← hlamdef] at hlam
  have hss := sgnK_mul_self w0
  split_ifs with hmem
  · rw [sgnK_inv]
    linear_combination (-(J.coeff μ)) * hss - sgnK P w0 * hlam
  · have hz : J.coeff lam = 0 := by
      by_cases hs : lam ∈ J.coeff.support
      · have ho : lam ∉ openChamberK P := fun ho => hmem (Finset.mem_filter.mpr ⟨hs, ho⟩)
        exact hJ.coeff_eq_zero_of_wall hw0 ho
      · exact Finsupp.notMem_support_iff.mp hs
    rw [hz] at hlam
    exact ((mul_eq_zero.mp hlam.symm).resolve_left (sgnK_ne_zero w0)).symm ▸ rfl

/-! ### Consequences -/

/-- The Weyl denominator is anti-invariant under the root reflections. -/
theorem isAntiK_weylElt : IsAntiK (weylElt P) := comapDual_rootReflection_weylElt'

/-- **The Weyl denominator is alternating under the whole Weyl group of `K`.** -/
theorem coeff_weylElt_smul (w : WK P) (ν : Weight P) :
    (weylElt P).coeff (w • ν) = sgnK P w * (weylElt P).coeff ν :=
  isAntiK_weylElt.coeff_smul w ν

/-- The product of the Weyl denominator with an invariant element is anti-invariant. -/
theorem IsInvK.isAntiK_weylElt_mul {Y : AT} (hY : IsInvK Y) : IsAntiK (weylElt P * Y) :=
  fun α => by rw [map_mul, comapDual_rootReflection_weylElt', hY α, neg_mul]

open scoped Classical in
/-- **Expansion of `Δ · Y`** for `Y` invariant under the root reflections of `K`. -/
theorem IsInvK.weylElt_mul_eq_sum_weylNum {Y : AT} (hY : IsInvK Y) :
    weylElt P * Y = ∑ ν ∈ (weylElt P * Y).coeff.support.filter (· ∈ openChamberK P),
      (weylElt P * Y).coeff ν • weylNum ν :=
  hY.isAntiK_weylElt_mul.eq_sum_weylNum

/-- The restricted characters are invariant. -/
theorem isInvK_fch (ρ : UnitaryRep P.group) : IsInvK (fch P ρ) :=
  fun α => comapDual_rootReflection_fch α ρ

/-- The Jacobian determinant of a construction is anti-invariant. -/
theorem isAntiK_det_derivMatrix (C : Construction P) : IsAntiK (derivMatrix P C).det :=
  comapDual_rootReflection_det_derivMatrix C

/-- The linear automorphism of `Lie(T_K)` underlying an element of the Weyl group of `K`. -/
def weylLin (w : WK P) : torusLie P ≃ₗ[ℝ] torusLie P :=
  (w : (rootPairingK P).Aut).coweightEquiv

theorem smul_eq_comp_weylLin (w : WK P) (ν : Weight P) :
    w • ν = ν ∘ₗ (weylLin w).toLinearMap := by
  refine LinearMap.ext fun u => ?_
  have h := LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply _ _ u
    (w : (rootPairingK P).Aut).toHom) ν
  exact h

theorem IsAntiK.comapDual_weylLin {J : AT} (hJ : IsAntiK J) (w : WK P) :
    comapDual (weylLin w).toLinearMap J = sgnK P w • J := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
  have h1 := coeff_comapDual_comp (weylLin w) J (w⁻¹ • μ)
  rw [← smul_eq_comp_weylLin, smul_inv_smul] at h1
  have h2 := hJ.coeff_smul w (w⁻¹ • μ)
  rw [smul_inv_smul] at h2
  rw [h1, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  linear_combination (-(J.coeff (w⁻¹ • μ))) * sgnK_mul_self w - sgnK P w * h2

/-- **Anti-invariance of the Weyl denominator under the whole Weyl group of `K`.** -/
theorem comapDual_weylLin_weylElt (w : WK P) :
    comapDual (weylLin w).toLinearMap (weylElt P) = sgnK P w • weylElt P :=
  isAntiK_weylElt.comapDual_weylLin w

/-! ### The Weyl denominator formula -/

variable (P) in
/-- Half the sum of the positive roots of `K`. -/
def rhoK : Weight P := (1 / 2 : ℝ) • ∑ α ∈ Φ, α

variable (P) in
/-- The cone spanned by the negative roots. -/
def negConeK : AddSubmonoid (Weight P) :=
  AddSubmonoid.closure ((fun α => -α) '' (Φ : Set (Weight P)))

theorem negConeK_chamber {x : Weight P} (hx : x ∈ negConeK P) : x (chamberPoint P) ≤ 0 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    have := ((mem_Phi_iff _).mp (Finset.mem_coe.mp hα)).2
    rw [LinearMap.neg_apply]
    linarith
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.add_apply]
    linarith

variable (P) in
/-- `∏_{α > 0} (1 - e^{-α})`. -/
def denomK : AT := ∏ α ∈ Φ, (1 - AddMonoidAlgebra.single (-α) (1 : ℂ))

theorem weylElt_eq_single_mul : weylElt P = AddMonoidAlgebra.single (rhoK P) 1 * denomK P := by
  have h (α : Weight P) : AddMonoidAlgebra.single ((1 / 2 : ℝ) • α) (1 : ℂ) -
      AddMonoidAlgebra.single (-((1 / 2 : ℝ) • α)) (1 : ℂ) =
      AddMonoidAlgebra.single ((1 / 2 : ℝ) • α) (1 : ℂ) *
        (1 - AddMonoidAlgebra.single (-α) (1 : ℂ)) := by
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 2
    module
  rw [weylElt, Finset.prod_congr rfl (fun α _ => h α), Finset.prod_mul_distrib,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one, rhoK, Finset.smul_sum, denomK]

theorem coeff_one_sub_single {α y : Weight P}
    (hy : (1 - AddMonoidAlgebra.single (-α) (1 : ℂ) : AT).coeff y ≠ 0) : y = 0 ∨ y = -α := by
  classical
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply] at hy
  by_contra hc
  push Not at hc
  simp [Ne.symm hc.1, Ne.symm hc.2] at hy

theorem support_prod_subset (T : Finset (Weight P)) (hT : T ⊆ Φ) (x : Weight P)
    (hx : (∏ α ∈ T, (1 - AddMonoidAlgebra.single (-α) (1 : ℂ)) : AT).coeff x ≠ 0) :
    x ∈ negConeK P := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hx
    by_cases h : (0 : Weight P) = x
    · rw [← h]
      exact zero_mem _
    · simp [h] at hx
  | insert a T ha ih =>
    rw [Finset.prod_insert ha] at hx
    have hmem := AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hx)
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hmem
    refine add_mem ?_ (ih (subset_trans (Finset.subset_insert _ _) hT) z
      (Finsupp.mem_support_iff.mp hz))
    rcases coeff_one_sub_single (Finsupp.mem_support_iff.mp hy) with rfl | rfl
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure ⟨a, Finset.mem_coe.mpr (hT (Finset.mem_insert_self _ _)),
        rfl⟩

theorem coeff_prod_zero (T : Finset (Weight P)) (hT : T ⊆ Φ) :
    (∏ α ∈ T, (1 - AddMonoidAlgebra.single (-α) (1 : ℂ)) : AT).coeff 0 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a T ha ih =>
    have hT' : T ⊆ Φ := subset_trans (Finset.subset_insert _ _) hT
    rw [Finset.prod_insert ha, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ih hT', neg_neg, add_zero, one_mul]
    have ha' : a ∉ negConeK P := fun h => by
      have := negConeK_chamber h
      have := ((mem_Phi_iff _).mp (hT (Finset.mem_insert_self _ _))).2
      linarith
    by_contra hne
    exact ha' (support_prod_subset T hT' a (by intro h0; apply hne; rw [h0, sub_zero]))

theorem coeff_weylElt_rhoK : (weylElt P).coeff (rhoK P) = 1 := by
  rw [weylElt_eq_single_mul, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel, one_mul,
    denomK, coeff_prod_zero _ subset_rfl]

theorem mem_negConeK_of_coeff_weylElt {μ : Weight P} (h : (weylElt P).coeff μ ≠ 0) :
    -rhoK P + μ ∈ negConeK P := by
  rw [weylElt_eq_single_mul, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at h
  exact support_prod_subset _ subset_rfl _ h

theorem twoWeylVector_eq :
    TauCeti.twoWeylVector (rootPairingK P) (baseK P) = ∑ α ∈ Φ, α := by
  classical
  rw [TauCeti.twoWeylVector_def]
  refine Finset.sum_bij (fun i _ => (i : Weight P)) (fun i hi => ?_) (fun i _ j _ h => Subtype.ext h)
    (fun β hβ => ?_) (fun i _ => rfl)
  · rw [TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots, baseK_isPos_iff] at hi
    exact (positiveRootsK_finite P).mem_toFinset.mpr hi
  · refine ⟨⟨β, ((mem_Phi_iff _).mp hβ).1⟩, ?_, rfl⟩
    rw [TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots, baseK_isPos_iff]
    exact (positiveRootsK_finite P).mem_toFinset.mp hβ

theorem coroot'_rhoK {i : RootIdx P} (hi : i ∈ (baseK P).support) :
    (rootPairingK P).coroot' i (rhoK P) = 1 := by
  rw [rhoK, map_smul, ← twoWeylVector_eq, TauCeti.coroot'_twoWeylVector _ _ hi, smul_eq_mul]
  norm_num

theorem rhoK_mem_openChamberK : rhoK P ∈ openChamberK P := by
  rw [openChamberK, RootPairing.mem_openDominantChamber]
  intro i hi
  rw [coroot'_rhoK hi]
  exact one_pos

theorem coroot'_negConeK_int (i : RootIdx P) {x : Weight P} (hx : x ∈ negConeK P) :
    ∃ z : ℤ, (rootPairingK P).coroot' i x = z := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨k, hk⟩ := rootK_int i.2 ((mem_Phi_iff _).mp (Finset.mem_coe.mp hα)).1
    refine ⟨-k, ?_⟩
    rw [map_neg, coroot'_rootPairingK, apply_corootK, hk]
    push_cast
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩

/-- A weight of the open chamber of the form `ρ_K - (sum of positive roots)` is `ρ_K`. -/
theorem eq_rhoK_of_mem_openChamberK {μ : Weight P} (hμ : μ ∈ openChamberK P)
    (hc : -rhoK P + μ ∈ negConeK P) : μ = rhoK P := by
  set x := -rhoK P + μ with hxdef
  have hle : ∀ j ∈ (baseK P).support, (rootPairingK P).coroot' j x ≥ 0 := by
    intro j hj
    obtain ⟨z, hz⟩ := coroot'_negConeK_int j hc
    have hμ' : ∀ i ∈ (baseK P).support, 0 < (rootPairingK P).coroot' i μ := by
      rw [openChamberK, RootPairing.mem_openDominantChamber] at hμ
      exact hμ
    have h1 := hμ' j hj
    have h2 : (rootPairingK P).coroot' j x = (rootPairingK P).coroot' j μ - 1 := by
      rw [hxdef, map_add, map_neg, coroot'_rhoK hj]
      ring
    rw [h2] at hz
    have h3 : (-1 : ℝ) < z := by linarith
    have h4 : (-1 : ℤ) < z := by exact_mod_cast h3
    rw [h2, hz]
    exact_mod_cast (show (0 : ℤ) ≤ z by omega)
  -- the pairing of `-x` with the sharp of every simple root is nonpositive
  have hsimple : ∀ j ∈ (baseK P).support, (-x) (weightSharp P (j : Weight P)) ≤ 0 := by
    intro j hj
    have hj0 : (j : Weight P) ≠ 0 := j.2.1
    have hpos := sharp_self_pos hj0
    have h := hle j hj
    rw [coroot'_rootPairingK, apply_corootK] at h
    rw [LinearMap.neg_apply, neg_nonpos]
    have : 0 ≤ 2 * x (weightSharp P (j : Weight P)) := by
      by_contra hneg
      push Not at hneg
      have := div_neg_of_neg_of_pos hneg hpos
      linarith
    linarith
  have hpos_root : ∀ α ∈ Φ, (-x) (weightSharp P α) ≤ 0 := by
    intro α hα
    have hαR := ((mem_Phi_iff _).mp hα).1
    have hp : (⟨α, hαR⟩ : RootIdx P) ∈ TauCeti.posRoots (rootPairingK P) (baseK P) := by
      rw [TauCeti.mem_posRoots, baseK_isPos_iff]
      exact (positiveRootsK_finite P).mem_toFinset.mp hα
    obtain ⟨f, -, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots _ _ hp
    have hf' : α = ∑ j ∈ (baseK P).support, f j • (j : Weight P) := hf
    rw [hf', map_sum, map_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    rw [map_nsmul, map_nsmul, nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hsimple j hj)
  have hcone : ∀ y ∈ negConeK P, 0 ≤ (-x) (weightSharp P y) := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨α, hα, rfl⟩ := hy
      rw [map_neg, map_neg, neg_nonneg]
      exact hpos_root α (Finset.mem_coe.mp hα)
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, map_add]
      linarith
  have h := hcone x hc
  have hx0 : x = 0 := by
    by_contra hne
    have := sharp_self_pos (neg_ne_zero.mpr hne)
    rw [map_neg, map_neg] at this
    linarith
  rw [hxdef, neg_add_eq_zero] at hx0
  exact hx0.symm

/-- **The Weyl denominator formula** `∏_{α>0}(e^{α/2} - e^{-α/2}) = ∑_{w ∈ W_K} sgn(w) e^{wρ_K}`. -/
theorem weylElt_eq_weylNum_rhoK : weylElt P = weylNum (rhoK P) := by
  classical
  have h := isAntiK_weylElt.eq_sum_weylNum (P := P)
  rw [Finset.sum_eq_single (rhoK P)] at h
  · rw [h, coeff_weylElt_rhoK, one_smul]
  · intro ν hν hne
    obtain ⟨hs, ho⟩ := Finset.mem_filter.mp hν
    exact absurd (eq_rhoK_of_mem_openChamberK ho
      (mem_negConeK_of_coeff_weylElt (Finsupp.mem_support_iff.mp hs))) hne
  · intro hn
    exact absurd (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
      rw [coeff_weylElt_rhoK]; exact one_ne_zero), rhoK_mem_openChamberK⟩) hn

end CartanDetection


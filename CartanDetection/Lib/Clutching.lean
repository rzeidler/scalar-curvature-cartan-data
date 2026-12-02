module
public import CartanDetection.Datum
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.VectorBundle.Basic

/-! The mapping torus of a unitary representation, in branch-cut trivializations.
Transport from a lift at time 1 to a lift at time 0 acts by ρ(g), not by its inverse. -/
@[expose] public section
noncomputable section
namespace CartanDetection
namespace Clutching

abbrev T := AddCircle (1 : ℝ)

/-- A branch of the time coordinate off the cut at [a]. -/
def lift (a : ℝ) (t : T) : ℝ := AddCircle.equivIco 1 a t

theorem exists_shift (a b : ℝ) (t : T) : ∃ n : ℤ, (n : ℝ) = lift a t - lift b t := by
  have he : ((lift a t - lift b t : ℝ) : T) = 0 := by
    rw [AddCircle.coe_sub]
    simp [lift]
  simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp he

def shift (a b : ℝ) (t : T) := (exists_shift a b t).choose

theorem cast_shift (a b : ℝ) (t : T) : (shift a b t : ℝ) = lift a t - lift b t :=
  (exists_shift a b t).choose_spec

@[simp] theorem shift_self (a : ℝ) (t : T) : shift a a t = 0 := by
  exact_mod_cast (cast_shift a a t).trans (sub_self _)

theorem shift_add (a b c : ℝ) (t : T) : shift b c t + shift a b t = shift a c t := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, cast_shift]
  ring

theorem continuousAt_shift {a b : ℝ} {t : T} (ha : t ≠ a) (hb : t ≠ b) :
    ContinuousAt (shift a b) t := by
  apply Real.isClosedEmbedding_intCast.isEmbedding.isInducing.continuousAt_iff.mpr
  simp only [Function.comp_def, cast_shift]
  exact (continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 a ha)).sub
    (continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 b hb))

def cutAt (t : T) : ℝ := by classical exact if t = 0 then 1/2 else 0

theorem ne_cutAt (t : T) : t ≠ (cutAt t : T) := by
  classical
  unfold cutAt
  split_ifs with hx
  · intro he
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp (he.symm.trans hx)
    simp only [zsmul_eq_mul, mul_one] at hn
    have h1 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have h2 : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
  · simpa using hx

/-- Mapping-torus bundle of (1,v) ∼ (0,ρ(g)v). The chart on the complement of [a]
uses the representative of t with a < t < a+1. On overlaps the transition is the
power of the gauge transformation prescribed by the difference of the two lifts. -/
def bundleCore {H : CompactLie} (ρ : UnitaryRep H) : VectorBundleCore ℂ (H.G × T) ρ.V ℝ := by
  classical
  exact {
    baseSet := fun a => {x | x.2 ≠ (a : T)}
    isOpen_baseSet := fun a => isClosed_singleton.isOpen_compl.preimage continuous_snd
    indexAt := fun x => cutAt x.2
    mem_baseSet_at := fun x => ne_cutAt x.2
    coordChange := fun a b x => ρ.act (x.1 ^ shift a b x.2)
    coordChange_self := by simp
    continuousOn_coordChange := by
      intro a b x hx
      apply ContinuousAt.continuousWithinAt
      apply ρ.smooth.continuous.continuousAt.comp
      have hs := (continuousAt_shift hx.1 hx.2).comp (continuous_snd.continuousAt (x := x))
      apply ContinuousAt.congr_of_eventuallyEq (f := fun y : H.G × T => y.1 ^ shift a b x.2)
        (continuous_fst.zpow _).continuousAt
      rw [ContinuousAt, nhds_discrete ℤ, Filter.tendsto_pure] at hs
      filter_upwards [hs] with y hy
      change shift a b y.2 = shift a b x.2 at hy
      simp only [hy]
    coordChange_comp := by
      intro a b c x _ v
      change (ρ.act (x.1 ^ shift b c x.2) * ρ.act (x.1 ^ shift a b x.2)) v = _
      rw [← map_mul, ← zpow_add, shift_add] }

end Clutching
end CartanDetection

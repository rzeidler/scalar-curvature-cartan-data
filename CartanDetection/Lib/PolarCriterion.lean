module
public import CartanDetection.Lib.ChartAvoidance
public import CartanDetection.Lib.FixedQuotient
public import TauCeti.Topology.Covering.Clopen
public import CartanDetection.Lib.PolarCoordinates
public import CartanDetection.Lib.PolarLattice

/-! Assembly of the topological part of fixed-group connectedness for the actual polar map.
The input still needed from compact Lie theory is the root realization, the
period lattice, invertibility on the regular locus and the codimension of the walls. The endpoint
fibre test, compactness, extension and contraction are conclusions, not inputs. -/
@[expose] public section
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace CartanDetection.Helgason
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
variable (U : CompactLie) (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
    (a : Submodule ℝ U.E) (Q : Set a)

abbrev CellParams := Angular U s a × closure Q

def cellPolar : C(CellParams U s a Q, U.G ⧸ fixed U s) :=
  (polar U s a).comp ⟨fun z => (z.1,z.2.val),by fun_prop⟩

def radial : C(unitInterval × CellParams U s a Q, U.G ⧸ fixed U s) :=
  (polar U s a).comp ⟨fun z => (z.2.1,z.1.val • z.2.2.val),by fun_prop⟩

abbrev QuotientModel := Subgroup.QuotientModelSpace (model U.E) (fixed U s)
local instance : ChartedSpace (QuotientModel U s) (U.G ⧸ fixed U s) :=
  Subgroup.quotientChartedSpaceOfIsClosed (model U.E) (isClosed_eq s.contMDiff_toFun.continuous continuous_id)

/-- The normalized ordinary roots are evaluated on an embedding `j` of the
radial space in a full toral space. A root restricting to zero never meets a
wall at `±1/2` and need not be removed from the index set. -/
theorem fixed_pathConnected_of_regular_cell [PathConnectedSpace U.G]
    {ι M N : Type} [Finite ι] [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup N]
    [NormedSpace ℝ N] [FiniteDimensional ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    (j : a →ₗ[ℝ] N) (hj : Function.Injective j) (sep : ∀ v, (∀ i, P.root' i (j v) = 0) → v = 0)
    (neg : ∀ v : a, mfderiv (model U.E) (model U.E) s 1 v.val = -v.val)
    (period : ∀ v : a, expV U v.val = 1 → j v ∈ P.corootSpan ℤ)
    (conn : IsPreconnected Q) (zero : (0 : a) ∈ closure Q)
    (walls : ∀ i v, v ∈ Q → |P.root' i (j v)| ≠ 1/2)
    {reg : Set (U.G ⧸ fixed U s)} (op : IsOpen reg)
    (loc : IsLocalHomeomorphOn (cellPolar U s a Q) (cellPolar U s a Q ⁻¹' reg))
    (hit : ∃ z, cellPolar U s a Q z ∈ reg)
    (thin : ThinInCharts (QuotientModel U s) regᶜ) : PathConnectedSpace (fixed U s) := by
  have cl : IsClosed ((fixed U s) : Set U.G) := isClosed_eq s.contMDiff_toFun.continuous continuous_id
  have : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp (compact_closed_cell
    (fun i => (P.root' i).comp j) sep conn zero (by norm_num : (0 : ℝ) < 1/2) walls)
  have jcont := j.continuous_of_finiteDimensional
  have zeroImage : (0 : N) ∈ closure (j '' Q) := j.map_zero ▸ mem_closure_image jcont.continuousAt zero
  have collapse (z : CellParams U s a Q) (hz : cellPolar U s a Q z = Origin U s) : z.2.val = 0 := by
    have hd := polar_double_period U s a neg z.1 z.2.val hz
    have hp := period ((2 : ℝ) • z.2.val) hd
    rw [map_smul] at hp
    have he := zero_of_doubled_period P (conn.image _ jcont.continuousOn) zeroImage
      (fun i _ ⟨v,hv,e⟩ => e ▸ walls i v hv) (mem_closure_image jcont.continuousAt z.2.prop) hp
    exact hj (he.trans j.map_zero.symm)
  have atZero (k : Angular U s a) : polar U s a (k,0) = Origin U s := by
    apply (polar_eq_origin U s a k 0).mpr
    change s (expV U 0) = expV U 0
    rw [show expV U 0 = 1 from mulInvariantExp_zero,map_one]
  let : PathConnectedSpace (U.G ⧸ fixed U s) :=
    QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk
  have hrp := thin.regular_pathConnected op
  let : PreconnectedSpace reg := isPreconnected_iff_preconnectedSpace.mp hrp.isConnected.isPreconnected
  let F := cellPolar U s a Q
  have cov := IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage op loc
    (fun S _ hS => (hS.isClosed.preimage F.continuous).isCompact)
  have : Nonempty (F ⁻¹' reg) := hit.elim fun z hz => ⟨⟨z,hz⟩⟩
  have onto : reg ⊆ range F := by
    intro x hx
    obtain ⟨z,hz⟩ := cov.isCoveringMap_restrictPreimage.surjective ⟨x,hx⟩
    exact ⟨z.val,congrArg Subtype.val hz⟩
  apply pathConnected_of_quotient_loops (model U.E) (fixed U s) cl
  intro γ
  obtain ⟨δ,hδ,hreg⟩ := thin.regular_representative op γ
  let t : Time := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨z,hz⟩ := onto (hreg t)
  apply hδ.trans (contract_regular_interior (cellPolar U s a Q) (radial U s a Q) ?_ ?_ ?_
    (QuotientGroup.mk (1 : fixed U s),⟨0,zero⟩) (atZero _) op loc δ hreg t z hz)
  · intro z
    change polar U s a (_, (0 : ℝ) • _) = _
    rw [zero_smul]; exact atZero _
  · intro z
    change polar U s a (_, (1 : ℝ) • _) = _
    rw [one_smul]; rfl
  · intro z hz t
    change polar U s a (_, t.val • z.2.val) = _
    rw [collapse z hz, smul_zero]; exact atZero _

end CartanDetection.Helgason

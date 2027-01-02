module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Stable

/-! Use weak convergence of the actual iterated reader only after fixing the pattern. The limiting graph value is the measured law of the same physical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ d : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ d)
open Letter.Period.Magnetic.Initial (Admissible Represents product_tested)
open Letter.Period.Magnetic.Initial.Window (OnPoints encoded integrate encode_place emit
  stack_plain encoded_stack placed_plain)
open Stress.Multiple.Expansion.Window (Block)
variable (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ)
    {E : Interaction.Kernel 2} {b : Block}
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Initial (Moments reader_moments)
open Letter.Packet.Sensor (step)
variable {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    {w : Fin n → Field 2 → Field 2} (hw : ∀ i, View μ d (L.scale i) (L.center i) (w i))
    (o : F.Tables) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hR : Respects θ o hA hv R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)
local notation "J" => Full.Child m S.r
open Letter.Period.Magnetic.Report (vacuum)
open Letter.Period.Magnetic.Initial
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Symmetry (Compatible)
open Calibration.Symmetry
variable (ρ : Group3 →* Equiv.Perm A) (x : Table.Map F.Tone)
    {γ : ℝ} (s : Slot.Room F u θ γ)
local notation "P" => Orbit.project (F := F) (u := u) ρ

open Filter
open scoped Topology
open Letter.Period.Magnetic
variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] {ν : Letters A} {G : Reference.Source} {T : Reference.Table A}
    (hreal : Reference.Realization K U G T μ ν)

local notation "obs" => Cylinder.read hA hu θ o (F.slice o θ.width)

include hμ hc in
theorem iterated_draw (l : ℕ) :
    (((step d K)^[l] U).sensor.draw μ) = K.push^[l] (U.sensor.draw μ) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',Letter.Packet.Sensor.push hc hμ,ih,Function.iterate_succ_apply']

include hμ hi hc hk hreal in
theorem live_frequency (ht : S.η = θ) (hp : 0 < u)
    (hπ : Cube.Preserves F (Flow.value F.cost F.period_pos o θ.width))
    (hK : Compatible ρ K) (hclear : 1 < S.clearance)
    (hf : ∀ Y, Full.Step.normalized ρ θ Y → Calibration.Gap.Release.Colors s o S x Y)
    (hn : Full.Step.normalized ρ θ Y)
    (hy : Measures θ hA hu obs d μ Y U vacant.value)
    {Z' : A → Mass F u} (hz : Tendsto (fun k => (S.action P x)^[k] Y) atTop (𝓝 Z'))
    (t : Letter.Pattern A) :
    obs (Cylinder.alphabet hA hp hu θ Z' t) = Letter.frequency ν t := by
  have hZ : Moments μ vacant.value := by
    rw [show vacant.value = fun _ => (1:ℝ) from funext vacant_value]
    exact fun _ => memLp_const _
  have hm := physical_iterates S hμ θ hA hu obs o hu hi (cylinder_respects hA hu θ o hi)
    hc hk ρ x s ht hπ hK hclear hf hn hy hZ
  let R := (obs).compContinuousMultilinearMap ((Cylinder.layout F t.1 hp hu).product θ hA hu)
  have hl := (R.cont.tendsto (fun i => Z' (t.2 (t.1.equivFin.symm i)))).comp
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hz (t.2 (t.1.equivFin.symm i)))
  have hv := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    ((continuous_entries.tendsto ν).comp hreal.sample) t.1) t.2
  refine tendsto_nhds_unique hl (hv.congr fun k => ?_)
  have he := pattern hμ hA hp hu θ o _ (hm k) t
  rw [iterated_draw hμ hc k] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Evaluate

/-! Apply the retained-coordinate query to the polynomial of
the whole finite family. Individual graphs need not carry a
separate radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


open Stress (magneticExtension)
open Stress.Insertion.Radial (Space UnitRadius)
open Joint.Change (exterior)
open Mobius.Table (act state)
open Network.Flow.Slot (Block)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : High.Panel h p (Space (magneticExtension K) Δ) U}

structure Model (m : High.Panel h p (Space (magneticExtension K) Δ) U) (k : Kit κ) : Prop where
  radial : m.t = Flow.radial K Δ F.ratio.val
  linear : LinearKit K Δ k m.f m.g m.D
  geometry : Thermal.Dose.Leg.Geometry K Δ
  prints : F.Prints Δ k
  outside : ∃ o : F.Tables,
    Steady F.cost F.period_pos o (High.weight m.a (Flow.reference K Δ k F.protect F.ratio.val)) ∧
      m.r = exterior F h o (F.slice o η.width)

namespace Model

variable (v : Model m k)
include v

theorem reads (hx : Related K Δ k m.a η S x X) : m.r x = listing K Δ k X := by
  obtain ⟨o,ho,he⟩ := v.outside
  rw [he]
  exact hx.exchange h p v.prints m.positive ho

theorem program_read {y : Space (magneticExtension K) Δ} (hy : Paired K Δ X y) (n : ℕ) :
    listing K Δ k (program K Δ k F n X) =
      m.g ((Channel.rest m.t m.f m.g m.D ^ n) (m.t y)) := by
  funext i
  have ht : UnitRadius F.ratio.val⁻¹ := ⟨inv_pos.mpr F.ratio.property,
    inv_le_one_of_one_le₀ F.ratio_ge⟩
  have hu := v.linear.read_run v.geometry F.ratio_ge (Slot.scale F n).property
    (hy.shrink v.geometry ht) n (v.linear.outside i)
  have hs : (Slot.scale F n).val * F.ratio.val^n = 1 := by
    rw [Slot.scale_val,inv_mul_cancel₀ (pow_pos F.ratio.property _).ne']
  rw [hs,stretch_one,Mobius.Table.stretch_stretch Δ (Slot.scale F n).property ht.1,
    ← Joint.Change.scale_step] at hu
  rw [v.linear.read,v.radial,program_eq]
  exact hu

theorem evaluate (hx : Related K Δ k m.a η S x X)
    {y : Space (magneticExtension K) Δ} (hy : Paired K Δ X y) : m.Q x = m.π y := by
  refine m.evaluate x y fun n => ?_
  rw [v.reads (hx.advance h m.positive n),map_smul,v.program_read hy]

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end

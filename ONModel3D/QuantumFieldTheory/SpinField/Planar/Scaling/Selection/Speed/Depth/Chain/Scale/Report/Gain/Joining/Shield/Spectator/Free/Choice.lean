module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier

/-! Select a common measurable response to countably many observations for all supported drawings, while retaining the microscopic limit at every separated drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Acceleration.Support (Fiber)
open Mobius.Table (diagram Sound)
variable {u r : ℝ} {V : Finset Site} {Φ : Flow.Frame κ} {w : Fiber Φ u r V}

abbrev data (w : Flow.Family) := Flow.draw (Flow.kinds w) w.2

theorem inspect_measurable (hs : Sound (normalizedKernel Q) Δ k A B)
    (hS : IsRawField S) (m : Mesh ν S p Q 1) (Y : Sight O) (n : ℕ) :
    Measurable fun x : Drawing A B s => inspect hν m Δ k B x.val Y n := by
  have hy := (bounded_project hS (axialUnit hν) (m.spacing n) Y.property.1).1
  exact Measurable.ite (clear_borel A B O)
    (response_borel hs (m.spacing n) (axialUnit hν (m.spacing n)).val hy ν)
    (measurable_const.mul (hs.measurable s))

omit [Fintype κ] in
theorem measured_valid (hs : Sound (normalizedKernel Q) Δ k Φ.protect Φ.ratio.val)
    (w : Fiber Φ u r V) : Valid Φ.protect Φ.ratio.val (data w.val) :=
  Flow.valid_draw hs.one_lt.le hs.large hs.ratio (fun _ => rfl) w.property.1

theorem MeasuredAt.memLp (hv : MeasuredAt hν m Δ k B D H q O x v) :
    MemLp v 2 (normalizedLaw Q).toMeasure :=
  MemLp.of_bound hv.1.aestronglyMeasurable (D^endpoints s * H^marks s)
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hv.2.1 ω))

theorem choose (hs : Sound (normalizedKernel Q) Δ k Φ.protect Φ.ratio.val)
    (h : Estimate hν S p Q Δ k Φ.protect Φ.ratio.val D H q)
    (hS : IsRawField S) (hp : p ≠ 0) (m : Mesh ν S p Q 1)
    (ht : Tendsto (fun n => law ν S (axialUnit hν) (m.spacing n)) atTop (𝓝 (normalizedLaw Q)))
    (O : Set (Point 2)) (u r : ℝ) (V : Finset Site)
    {ι : Type} [Countable ι] [Nonempty ι] (Y : ι → Field 2 → ℝ)
    (hm : ∀ i, Measurable[info O] (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1) :
    ∃ v : Fiber Φ u r V → Field 2 → ℝ,
      (∀ w, MeasuredAt hν m Δ k Φ.ratio.val D H q O (data w.val) (v w)) ∧
      ∀ i, Measurable fun w => ∫ ω, Y i ω * v w ω ∂(normalizedLaw Q).toMeasure := by
  let f := fun n (w : Fiber Φ u r V) (Z : Sight O) =>
    inspect hν m Δ k Φ.ratio.val (data w.val) Z n
  refine select_record f (fun w v => MeasuredAt hν m Δ k Φ.ratio.val D H q O
    (data w.val) v) ?_ (fun w Z => inspect_bounded h hS hs.pos m (measured_valid hs w) Z)
    (fun w W hw => inspect_limit h hS hp hs.pos m ht (measured_valid hs w) W hw)
    (fun _ _ hv => hv.memLp) Y hm hb
  intro n Z
  have h₀ : Measurable fun w : Fiber Φ u r V =>
      (⟨w.val,w.property.1⟩ : {w : Flow.Family // Flow.Legal Φ.protect Φ.ratio.val w.2}) :=
    measurable_subtypeVal.subtype_mk
  exact (Flow.measurable_drawn hs.one_lt hs.large hs.ratio
    (F := fun _ x => inspect hν m Δ k Φ.ratio.val x Z n)
    (fun _ => inspect_measurable hs hS m Z n)).comp h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end

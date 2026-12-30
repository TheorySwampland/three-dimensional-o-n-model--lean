module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Indicator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row

/-! Every joint indicator for the two magnetic records converges in
mean square on the thermal coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Critical MeasureTheory Recovery.Separation.Transfer
open QFTInfra.Foundation (Point)
open Recovery (Cut)


open Recovery.Relay.Label (mark)
open Recovery.Strong.Mesh (field)
open Equator.Contact.Outer.Redraw (flag)
open Equator.Contact.Outer.Entry (both square_both)

private theorem mark_both {Ω I J : Type*} [DecidableEq I] [DecidableEq J]
    (a : Ω → I) (b : Ω → J) (i : I × J) :
    mark (fun x => (a x,b x)) i = both a b i := by
  obtain ⟨i,j⟩ := i
  funext x
  by_cases hi : a x = i <;> by_cases hj : b x = j <;> simp [mark,both,flag,hi,hj]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}
    {D E : Set (Point 2)} {b c : ℕ → Cut}

private theorem sample_square (r : Surface.Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hb : Recovery.Block.Generates D μ b) (j : ℕ) (i : Recovery.Cell.Row j) :
    Square ρ (fun n x => flag i (Opening.Block.Distance.sample S z a b j n (π n x)))
      (fun x => flag i (Recovery.Cell.read b j (G x))) := by
  change Square ρ (fun n x => flag i (Recovery.Cell.read b j (field S (fun _ => z n) (a n) (π n x))))
    (fun x => flag i (Recovery.Cell.read b j (G x)))
  have hF (n : ℕ) : Measurable (field S (fun _ => z n) (a n) ∘ π n) :=
    (r.measurable n).comp (r.mesh n).measurable
  refine ⟨Recovery.Strong.Coupling.row_memLp ρ b j (flag i) r.field.measurable,
    fun n => Recovery.Strong.Coupling.row_memLp ρ b j (flag i) (hF n),?_⟩
  exact Recovery.Block.Union.Coupling.row_of_tests (F := fun n => field S (fun _ => z n) (a n) ∘ π n)
    hF r.field.measurable r.field.map_eq hb (fun k => r.limit (b k).test) j (flag i)

/-- Every joint label indicator of the two magnetic readouts converges in mean square. -/
theorem mark_sample (r : Surface.Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hb : Recovery.Block.Generates D μ b) (hc : Recovery.Block.Generates E μ c)
    (j k : ℕ) (i : Recovery.Cell.Row j × Recovery.Cell.Row k) :
    Square ρ (fun n => mark (fun σ => (Opening.Block.Distance.sample S z a b j n σ,Opening.Block.Distance.sample S z a c k n σ)) i ∘ π n)
      (mark (fun φ => (Recovery.Cell.read b j φ,Recovery.Cell.read c k φ)) i ∘ G) := by
  simp only [mark_both]
  exact square_both (sample_square r hb j) (sample_square r hc k) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

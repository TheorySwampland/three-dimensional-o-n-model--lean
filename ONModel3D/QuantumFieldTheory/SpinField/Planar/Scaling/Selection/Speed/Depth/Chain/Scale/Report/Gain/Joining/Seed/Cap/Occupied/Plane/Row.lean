module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Integrate

/-! Use one clipping condition on both local rows for the registered pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Slot (Mass Local price point)
open Lens (Away light View linked)
open Letter.Period.Magnetic.Initial (Tested)
open Real (exp)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b d U r C A Δ ζ K : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {s : Mark.Book κ} {η η₀ θ : Wide}
    (p : Grade.Raw l s η C A Δ) (v : View F c r)

def row (p : Grade.Raw l s η C A Δ) (v : View F c r) (d : ℝ)
    (z : Local G b × Local G b) :=
  if Clear G c d z.1.val ∧ Clear G c d z.2.val then
    amplify l z.1.val * amplify l z.2.val * linked p v (chart z.1.val) (chart z.2.val)
  else 0

private theorem restricted {X : Type} [MeasurableSpace X] {P : X → Prop}
    {w : X → ℝ} {q : X → Graph} {f : Graph × Graph → ℝ}
    (hP : MeasurableSet {x | P x}) (hw : Measurable w) (hq : Measurable q) (hf : Measurable f) :
    Measurable fun z : X × X =>
      if P z.1 ∧ P z.2 then w z.1 * w z.2 * f (q z.1,q z.2) else 0 :=
  Measurable.ite ((hP.preimage measurable_fst).inter (hP.preimage measurable_snd))
    (((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul
      (hf.comp ((hq.comp measurable_fst).prodMk (hq.comp measurable_snd)))) measurable_const

set_option maxHeartbeats 1500000 in
theorem measurable_row (d : ℝ) :
    Measurable (row (G := G) (b := b) p v d) := by
  have h₀ : Measurable (fun w : Network.Flow.Family => Network.Flow.count w.2) :=
    measurable_family fun _ => measurable_count
  have h : Measurable (fun x : Local G b => amplify l x.val) :=
    (measurable_from_nat (f := fun n : ℕ => l.a^n)).comp
      (h₀.comp measurable_subtypeVal)
  have hm : Measurable (fun x : Local G b => chart x.val) :=
    (Graph.measurable_single Atlas.north Atlas.north_norm).comp measurable_subtypeVal
  have hc : MeasurableSet {x : Local G b | Clear G c d x.val} :=
    (measurable_clear (G := G) (c := c) (d := d)).preimage measurable_subtypeVal
  exact restricted (P := fun x : Local G b => Clear G c d x.val) hc h hm (Observe.physical p v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end

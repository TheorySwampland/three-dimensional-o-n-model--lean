module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Actual

/-! Expand each actual exterior factor over its private words only after the common field has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Packet.Sensor (D)
open Selection.Letter.Packet.Field (child)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Initial.Window (View)
open Precision.Chart.Child (indices)
open Precision.Visit (chartLayout dilation_width dilation parent together flatten_word)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Translation.Placement (Index Decoder tests)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)
open scoped Classical

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ}
    {m R K : ℕ} {v : Site} {V : Finset Site} (hk : 2 ≤ K)
open UniqueCFT.Report (Law)
open Occupied.Window (observe paired)
variable (a : Decoder Index (Word A m)) (t : Site → Word A m → ℝ)

theorem pattern_square (μ : FieldLaw 2) (e : Probe → SpinTest 2) (x : (↥V → Word A m)) :
    MemLp (pattern a Δ R v hk x ∘ Reference.Reflection.read e) 2 μ.toMeasure := by
  have hm : Measurable (pattern a Δ R v hk x) :=
    Finset.measurable_prod _ fun i _ => (Occupied.Window.channel a Δ R v hk).measurable i.val (x i)
  refine MemLp.of_bound (hm.comp (Reference.Reflection.measurable_read e)).aestronglyMeasurable 1
    (.of_forall fun ω => ?_)
  let r := Law.array fun i : ↥V =>
    (Occupied.Window.channel a Δ R v hk).read (Reference.Reflection.read e ω) i.val
  change ‖r.mass x‖ ≤ 1
  rw [Real.norm_of_nonneg (r.positive x).le]
  exact r.le_one x

theorem sum_pattern (e : Probe → SpinTest 2) (ω : Field 2) :
    observe a Δ R v hk V t e ω =
      ∑ x : (↥V → Word A m), pattern a Δ R v hk x (Reference.Reflection.read e ω) * fee t x := by
  let r := (Occupied.Window.channel a Δ R v hk).read (Reference.Reflection.read e ω)
  have he : observe a Δ R v hk V t e ω = ∏ i : ↥V, (r i.val).mean (t i.val) := by
    rw [prod_coe_sort V (fun i => (r i).mean (t i))]
    exact prod_congr rfl fun i _ => by rw [Occupied.Window.test_read]; rfl
  rw [he]
  simp only [Law.mean,Fintype.prod_sum,prod_mul_distrib]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end

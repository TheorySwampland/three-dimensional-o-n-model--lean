module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Cosh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Origin

/-! A local graph gives summability for every compact projection, including both signs and all test amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Critical.Interaction (Kernel)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (compact_power diagonal)

variable {K : Critical.Interaction.Kernel 2}

theorem series_from_reads (hr : Reads g η d L K) (hw : Admissible F η d)
    (hm : RepresentsCompactMoments μ K) (hp : Collision.HasProducts μ)
    (f : SpinTest 2) (hf : Supported q f) : seriesTest μ f := by
  obtain ⟨Δ,σ,hs,hl,hu,hd⟩ := hw
  let c := fun j => ⇑(channels f j)
  have hs' (j) : tsupport ⇑(channels f j) ⊆ closedBall 0 q :=
    (tsupport_projectTest_subset (N := 2) j f).trans hf
  have ht := g.integrable_test η c (fun _ => 1) (fun j => (channels f j).continuous)
    (by simp) hs hl hu hd L
  refine (sample_sum ht.1 ht.2).summable.congr fun k => ?_
  rw [compact_power hp hm hf.compact,diagonal,
    Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment.mixed,mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [g.test_draw,integral_const_mul,one_div]
  exact congrArg ((k.factorial:ℝ)⁻¹ * ·) (hr.integral l (f := channels f) hs')

theorem Bounded.of_reads (hr : Reads g η d L K) (hw : Admissible F η d)
    (hm : RepresentsCompactMoments μ K) (hp : Collision.HasProducts μ) : Bounded q μ :=
  Moving.exponential hp (series_from_reads hr hw hm hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end

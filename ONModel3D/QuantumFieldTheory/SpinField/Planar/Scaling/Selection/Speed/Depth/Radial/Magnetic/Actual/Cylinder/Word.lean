module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Center

/-! Identify the scalar word limits on the original alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Meet.Reading (Tests)
open Reference.Action Reference.Action.Series MvPowerSeries

namespace Profile

variable [TopologicalSpace A] [DiscreteTopology A] {w : Data v D x U} (z : Profile w)

theorem box_word (n N : ℕ) (y : Recovery.Letter.Word A N) :
    Tendsto (fun i => Reverse.extend (w.F i n (w.R i)) ((Test.tests A).word (box N) y)) U
      (𝓝 (z.g n 0 (inject v.fixed N (Sensor.point y)))) := by
  refine (z.law n 0 N (Sensor.point y)).congr' ?_
  filter_upwards [w.panel.eventually (eventually_ge_atTop N)] with i hi
  rw [sample_apply _ hi,Reverse.extend_apply,Ray.crop_word hi,Data.row,index_zero]

theorem word (n : ℕ) (t : Letter.Pattern A) :
    Tendsto (fun i => Reverse.extend (w.F i n (w.R i)) ((Test.tests A).word t.1 t.2)) U
      (𝓝 (coeff (Finsupp.single () (n+1)) (Letter.Center.Test.words v.estimates (z.G 0) t))) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box t.1).exists
  let W : Finset (Recovery.Letter.Word A N) := univ.filter fun y => Meet.Reading.project hN y = t.2
  have he : (LocalTest.label (hk := v.fixed)).mark t.1 t.2 (Meet.Restart.Layer.unitTest v.estimates) =
      ∑ y ∈ W, inject v.fixed N (Sensor.point y) := by
    refine Subtype.ext ?_
    rw [Meet.Restart.Layer.unitTest,LocalTest.label_one v.estimates,Submodule.coe_sum]
    change (Hilbert.tests v.q).word t.1 t.2 = ∑ y ∈ W,
      (Hilbert.tests v.q).expand (box N) (Sensor.point y)
    rw [(Hilbert.tests v.q).split _ _ hN t.2]
    exact sum_congr rfl fun y _ => by simp [Tests.expand,Sensor.point,ite_smul]
  rw [Letter.Center.Test.words,Letter.Center.reading,value_embed,he,g_coeff,map_sum]
  refine (tendsto_finsetSum W fun y _ => z.box_word n N y).congr' (.of_forall fun i => ?_)
  dsimp only
  rw [(Test.tests A).split _ _ hN t.2,map_sum]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end

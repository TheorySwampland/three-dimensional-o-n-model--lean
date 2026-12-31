module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Word

/-! The center detector identity survives at every positive order. -/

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

open Module MvPowerSeries

namespace Profile

variable [TopologicalSpace A] [DiscreteTopology A]
    {ι : Type} [Fintype ι] (b : Basis ι ℝ X)
    {y : ι → ℝ} {w : Data v D (b.equivFunL.symm y) U} (z : Profile w)

theorem calibrated : Axis.Calibrated v b D z.G y := by
  intro n i
  have hcol (a : ↥D.sites → A) := (z.word n ⟨D.sites,a⟩).mul_const (b.repr (D.test a) i)
  simp only [Letter.column_apply,show algebraMap ℝ (MvPowerSeries Unit ℝ) = C from rfl,
    map_sum,coeff_mul_C]
  refine tendsto_nhds_unique (tendsto_finsetSum univ fun a _ => hcol a)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [w.axis.calibrated n] with s hs
  rw [← Ray.center D w.hN (w.hs s),Meet.Detection.Cylinders.operator_apply,Detector.eval] at hs
  have he := congrArg (fun v => b.repr v i) hs
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul] at he
  refine Eq.trans ?_ he.symm
  split_ifs
  · exact (congrFun (b.equivFunL.apply_symm_apply y) i).symm
  · simp

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end

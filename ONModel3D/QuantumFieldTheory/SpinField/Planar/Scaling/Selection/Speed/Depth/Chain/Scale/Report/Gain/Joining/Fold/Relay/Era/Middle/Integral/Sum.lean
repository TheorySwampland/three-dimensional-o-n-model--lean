module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Reading

/-! Extract the original unperturbed word once for the full sum of axial errors, preserving the sign and multiplicity of every letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter MeasureTheory Finset WordJet PowerSeries Reference
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Survey (Index)
open scoped Classical Topology

variable {k : ℕ} {E H : ℝ} {p : List Signal.Mark} {δ R : ℝ}
    {a : Direction} {f : Site → Direction} {g : Index p → Site → Direction}
    {A : Direction} {W : Index p → Direction}

theorem combine (ha : testNorm k 1 a ≤ H)
    (h : testNorm k 1 ((∑ c ∈ Belt.main p δ R, f c) - A) ≤ E)
    (hg : ∀ i : Index p,
      testNorm k 1 ((∑ c ∈ Belt.side (p.get i).2.1 δ R, g i c) - W i) ≤ E) :
    testNorm k 1 (Belt.interior p δ R f (fun i c => a*g i c) -
      (A-a*∑ i, W i)) ≤ E + H*(p.length*E) := by
  let v := fun i : Index p => ∑ c ∈ Belt.side (p.get i).2.1 δ R, g i c
  have hv : testNorm k 1 ((∑ i, v i) - ∑ i, W i) ≤ p.length*E := by
    rw [← Finset.sum_sub_distrib]
    refine (map_sum_le_sum ..).trans ((sum_le_sum fun i _ => hg i).trans ?_)
    simp [Index]
  unfold Belt.interior
  simp_rw [← Finset.mul_sum]
  rw [sub_sub_sub_comm,← mul_sub]
  exact (map_sub_le_add ..).trans (add_le_add h ((map_mul_le_mul ..).trans
    (mul_le_mul ha hv (apply_nonneg ..) ((apply_nonneg ..).trans ha))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end

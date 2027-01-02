module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Coarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pool all logarithmic losses using a single positive coefficient which is independent of the depth vector and scale ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

def margin (c : ℝ) :=
  1 + 8*unitVolume * (Real.log (2*c^2) + Real.log (4*c) + 1)

theorem logs (hc : 1 ≤ c) :
    0 ≤ Real.log (2*c^2) ∧ 0 ≤ Real.log (4*c) :=
  ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hc)),
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hc)⟩

theorem margin_pos (hc : 1 ≤ c) : 0 < margin c := by
  obtain ⟨hl,hr⟩ := logs hc
  have hv := unitVolume_pos
  unfold margin
  positivity

theorem total {N V X : ℝ} (hc : 1 ≤ c) (hN : 0 ≤ N) (hV : 0 ≤ V) (hX : 0 ≤ X) :
    V + N * (8*unitVolume * Real.log (2*c^2)) +
      8*unitVolume * (N * Real.log (4*c) + X) ≤ margin c * (N+V+X) := by
  obtain ⟨hl,hr⟩ := logs hc
  have hv := unitVolume_pos
  have hA : 1 ≤ margin c := le_add_of_nonneg_right (by positivity)
  have hB : 8*unitVolume * (Real.log (2*c^2) + Real.log (4*c)) ≤ margin c := by
    unfold margin
    linarith only [hv]
  have hC : 8*unitVolume ≤ margin c := by
    unfold margin
    linarith only [mul_nonneg hv.le hl,mul_nonneg hv.le hr]
  linarith only [mul_le_mul_of_nonneg_right hA hV,mul_le_mul_of_nonneg_right hB hN,
    mul_le_mul_of_nonneg_right hC hX]

theorem tally [Fintype I] (c t : ℝ) (d : I → ℕ) :
    (∑ i, 8*unitVolume * (Real.log (4*c) + d i*Real.log t)) =
      8*unitVolume * (Fintype.card I * Real.log (4*c) + Real.log t * (∑ i, d i : ℕ)) := by
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,Nat.cast_sum,
    mul_comm (Real.log t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end

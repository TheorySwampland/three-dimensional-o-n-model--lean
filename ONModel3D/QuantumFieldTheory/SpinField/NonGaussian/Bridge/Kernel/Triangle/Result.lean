module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Free

/-! The same-sign triangle of `large-charge/collisionlimit.md` (3)
at a finite sink and its one-arm limit, `embedding/association/three-shell.md`
(3). The denominator of the directed background is the response at
the fixed background endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {β : ℝ} {P : Site → ℝ}

private theorem pair_origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : Site) :
    (∫ σ, re (point (σ x) * point (σ y) / point (σ 0) ^ 2) ∂ν.toMeasure) =
      fourPoint ν 0 0 x y := by
  rw [fourPoint_swap, fourPoint]
  simp only [sq]

private theorem single_origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) :
    (∫ σ, re (point (σ x) / point (σ 0)) ∂ν.toMeasure) = spinTwoPoint ν x := by
  unfold spinTwoPoint
  apply integral_congr_ae
  filter_upwards with σ
  rw [real_inner_comm, inner_eq]

theorem origin_triangle (hβ : 0 ≤ β) (z y b : Site) :
    fourPoint (freeState β) 0 0 z y * spinTwoPoint (freeState β) b ≤
      fourPoint (freeState β) 0 0 z b * spinTwoPoint (freeState β) y +
      fourPoint (freeState β) 0 0 y b * spinTwoPoint (freeState β) z := by
  simpa only [pair_origin, single_origin] using freeState_pair_triangle hβ z y b 0

/-- All three permutations use the same remote endpoint `b`. -/
theorem finite_sink_triangle (hβ : 0 < β) (y z b : Site) :
    let μ := freeState β
    let G := spinTwoPoint μ
    let F := fun x => fourPoint μ 0 0 x b / G b
    |F z * G y - F y * G z| ≤ fourPoint μ 0 0 z y ∧
      fourPoint μ 0 0 z y ≤ F z * G y + F y * G z := by
  dsimp only
  have hb := spinTwoPoint_pos hβ b
  have hz := origin_triangle hβ.le z b y
  have hy := origin_triangle hβ.le y b z
  rw [fourPoint_comm_right _ _ _ b y] at hz
  rw [fourPoint_comm_right _ _ _ b z, fourPoint_comm_right _ _ _ y z] at hy
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hb,
    abs_sub_le_iff, ← sub_div, ← sub_div, div_le_iff₀ hb, div_le_iff₀ hb]
  exact ⟨⟨by linarith only [hz], by linarith only [hy]⟩, origin_triangle hβ.le z y b⟩

theorem IsVisit.triangle (hP : IsVisit betaChi P) (y z : Site) :
    |P z - spinTwoPoint (freeState betaChi) z * P y / spinTwoPoint (freeState betaChi) y| ≤
      background (freeState betaChi) y 0 z ∧
    background (freeState betaChi) y 0 z ≤
      P z + spinTwoPoint (freeState betaChi) z * P y / spinTwoPoint (freeState betaChi) y := by
  obtain ⟨b,hb,hshift⟩ := exists_shift_sequence
  let G := spinTwoPoint (freeState betaChi)
  have hz := (hP.tendsto_origin hb z (hshift (-z))).mul_const (G y)
  have hy := (hP.tendsto_origin hb y (hshift (-y))).mul_const (G z)
  have hlo := le_of_tendsto (hz.sub hy).abs (Eventually.of_forall fun n =>
    (finite_sink_triangle betaChi_pos y z (b n)).1)
  have hhi := ge_of_tendsto (hz.add hy) (Eventually.of_forall fun n =>
    (finite_sink_triangle betaChi_pos y z (b n)).2)
  have hp : 0 < G y := spinTwoPoint_pos betaChi_pos _
  change |P z - G z * P y / G y| ≤ fourPoint (freeState betaChi) 0 0 z y / G y ∧
    fourPoint (freeState betaChi) 0 0 z y / G y ≤ P z + G z * P y / G y
  rw [mul_comm (G z), sub_div' hp.ne', add_div' _ _ _ hp.ne',
    abs_div, abs_of_pos hp]
  exact ⟨div_le_div_of_nonneg_right hlo hp.le, div_le_div_of_nonneg_right hhi hp.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end

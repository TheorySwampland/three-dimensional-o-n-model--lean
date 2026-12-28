module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-!
# Finite lattice domain for the magnetic approximation

A single box contains all sites of the reflected cube, including on
meshes where the inverse spacing is not an integer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def center : Point 2 := ![-2,0,0]

theorem cube_eq_ball : cube = Metric.ball center 1 := by
  ext x
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff zero_lt_one]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i
    · change |x 0 - -2| < 1
      exact abs_lt.mpr ⟨by linarith only [h₀],by linarith only [h₁]⟩
    · simpa [center] using h₂
    simpa [center] using h₃
  intro h
  have h₀ : |x 0 - -2| < 1 := h 0
  have he := abs_lt.mp h₀
  exact ⟨by linarith only [he],by linarith only [he],by simpa [center] using h 1,
    by simpa [center] using h 2⟩

theorem cube_bound {x : Point 2} (hx : x ∈ cube) : ‖x‖ ≤ 3 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact abs_le.mpr ⟨hx.1.le,hx.2.1.le.trans (by norm_num)⟩
  · exact hx.2.2.1.le.trans (by norm_num)
  exact hx.2.2.2.le.trans (by norm_num)

def board (a : Spacing) := box (6 * meshRadius a)

theorem distance (a : Spacing) (x y : Site) :
    dist (location a x) (location a y) = a.val * dist x y :=
  dist_sample_site a x y

theorem on_board {a : Spacing} {x : Site} (hx : location a x ∈ cube) : x ∈ board a := by
  have hb : a.val * ‖x‖ ≤ 3 := (norm_sample_site a x).symm.trans_le (cube_bound hx)
  have hR : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hr := (inv_le_iff_one_le_mul₀ hR).mp (inv_meshRadius_le a)
  rw [board, mem_box_norm, Nat.cast_mul, Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ a.property
  linarith only [hb, hr]

theorem board_card (a : Spacing) :
    ((board a).card : ℝ) ≤ 2197 * (meshRadius a : ℝ)^3 := by
  have hn : (1:ℝ) ≤ meshRadius a := by exact_mod_cast meshRadius_pos a
  rw [board,box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (by linarith only [hn] : (2:ℝ) * (6 * meshRadius a) + 1 ≤ 13 * meshRadius a) 3).trans_eq ?_
  ring

theorem board_row {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) {x : Site}
    (hx : x ∈ board a) :
    ∑ y ∈ board a, twoPoint ν (y-x) ≤
      144 * slidingConstant * boxSum ν (meshRadius a) := by
  let R := meshRadius a
  have hR : 0 < R := meshRadius_pos a
  have hg := Threshold.twoPoint_nonneg hν
  have hl : R ≤ 2 * (6 * R) := by omega
  have hr := Threshold.boxSum_scale hν hR hl
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    div_le_iff₀ (by positivity)] at hr
  refine (sum_spinTwoPoint_le hg
    (fun y hy => sub_mem_double_box (show y ∈ box (6 * R) from hy) hx)).trans (hr.trans_eq ?_)
  change _ = 144 * slidingConstant * boxSum ν R
  field_simp
  ring

theorem mesh_grows : Tendsto meshRadius atBot atTop :=
  tendsto_iff_seq_tendsto.mpr fun _ ha => meshRadius_tendsto (tendsto_spacing_zero.comp ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end

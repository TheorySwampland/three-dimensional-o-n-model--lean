module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Witness
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! The one-sided comparison of charge weights and a strict gain
at one fixed dilation play different roles. The first already gives
the absolute lower powers of the susceptibility and all separated
points. Failure of the interval powers then entails a specific family
of long annuli with excess charge mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold
open IntegerCharge.Growth.History (State)

variable {ν : State} {M : ℝ}

theorem strict_of_weight (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (h : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ)^(3/2+δ) ≤ boxSum ν R ∧
      ∀ x ∈ box R, c * (R : ℝ)^(-3/2+δ) ≤ twoPoint ν x := by
  obtain ⟨ε,d,hε,hd,hl⟩ := lower_of_weight hν hM h
  obtain ⟨B,hB,hb⟩ := history_of_weight hν hM h
  obtain ⟨w,hw,ha⟩ := density_lower hν (by norm_num : (1:ℝ) ≤ 3/2) hB hb 3
  let δ := min ε (1/4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨δ,min d (w*d),hδ,lt_of_le_of_lt (min_le_right ..) (by norm_num),
    by positivity,fun R hR => ?_⟩
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have he : d * (R : ℝ)^(3/2+δ) ≤ boxSum ν R :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hR) (add_le_add_right (min_le_left ..) _)) hd.le).trans (hl R hR)
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans he,
    fun x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
    (le_trans ?_ ((ha R hR).trans (Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hx))))
  rw [boxDensity,mul_assoc,show -3/2+δ = 3/2+δ-3 by ring, Real.rpow_sub hp,
    Real.rpow_ofNat,← mul_div_assoc d]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity)) hw.le

theorem powers_or_long_interval (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (h : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    (∃ η c C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        c * ((R : ℝ)/r)^(3/2+η) ≤ boxSum ν R / boxSum ν r ∧
        boxSum ν R / boxSum ν r ≤ C * ((R : ℝ)/r)^(2-η) ∧
        c * ((R : ℝ)/r)^(1+η) * axial ν R ≤ axial ν r ∧
        axial ν r ≤ C * ((R : ℝ)/r)^(3/2-η) * axial ν R) ∨
    (∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ n : ℕ,
      let j := u n + 4*(n+1)
      ((n:ℝ)+1) * volumeWeight ν j ≤
        8192*M*(Charge.mass ν (2^j) - Charge.mass ν (2^(u n))) ∧
      ∀ i : ℕ, u n ≤ i → i ≤ j →
        volumeWeight ν i ≤ M*volumeWeight ν j ∧ volumeWeight ν j ≤ 2*M*volumeWeight ν i) := by
  by_cases hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * Charge.mass ν (2^j) ≤ volumeWeight ν j
  · obtain ⟨c,hc,he⟩ := hc
    exact .inl (powers_of_charge_axis hν hc he)
  · exact .inr (long_interval hν hc hM h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Step
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! If no fixed fraction of the charge mass is visible on the axis,
find windows with arbitrarily large ratios of outer to inner radius
and negligible charge mass outside the inner cube. The middle radius
will be used as the physical normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {i n : ℕ}

theorem thin_windows (hν : IsFreeBoundaryState betaChi ν)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * Charge.mass ν (2^j) ≤ volumeWeight ν j) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ n : ℕ,
      ((2:ℝ)^(u n+2*n))^3 * Charge.axial ν (2^(u n)) ≤
        (1 / ((n:ℝ)+1)) * Charge.mass ν (2^(u n)) ∧
      Charge.mass ν (2^(u n+2*n)) - Charge.mass ν (2^(u n)) ≤
        (1 / ((n:ℝ)+1)) * Charge.mass ν (2^(u n)) := by
  have hs (n : ℕ) : ∃ i ≥ n, 27*((2:ℝ)^(2*n))^3 * volumeWeight ν i ≤
      (1 / ((n:ℝ)+1)) * Charge.mass ν (2^i) := by
    let B := 27*((2:ℝ)^(2*n))^3
    have hb : 0 < B := by unfold B; positivity
    by_contra! he
    refine h ⟨1/((n:ℝ)+1) / B,by positivity,eventually_atTop.mpr ⟨n,fun i hi => ?_⟩⟩
    rw [div_mul_eq_mul_div,div_le_iff₀' hb]
    exact (he i hi).le
  choose u hu hv using hs
  refine ⟨u,tendsto_atTop_mono (f := id) hu tendsto_id,fun n => ⟨?_,?_⟩⟩
  · have ht := hv n
    have hp := mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^(2*n))^3) (weight_pos hν (u n)).le
    rw [pow_add,mul_pow]
    unfold volumeWeight at ht hp
    linarith only [hp,ht]
  · exact (sub_le_iff_le_add'.mpr (shell_step hν (u n) (2*n))).trans (hv n)

theorem inner_norm {x : Site} (hx : x ∈ box (2^i)) :
    ‖point (i+n) x‖ ≤ ((2:ℝ)^n)⁻¹ := by
  rw [Harmonic.Volume.snap_norm,pow_add,← div_div]
  have hu := Critical.mem_box_norm.mp hx
  rw [Nat.cast_pow,Nat.cast_two] at hu
  exact (div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hu)
    (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (one_div _)

theorem outer_norm {x : Site} (hx : ‖point (i+n) x‖ ≤ (2:ℝ)^n) :
    x ∈ box (2^(i+2*n)) := by
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at hx
  rw [Critical.mem_box_norm,Nat.cast_pow,Nat.cast_two,← show n+(i+n) = i+2*n by omega,pow_add]
  exact hx

theorem separated_of_thin (hν : IsFreeBoundaryState betaChi ν) {u : ℕ → ℕ}
    (h : ∀ n : ℕ, ((2:ℝ)^(u n+2*n))^3 * Charge.axial ν (2^(u n)) ≤
      (1 / ((n:ℝ)+1)) * Charge.mass ν (2^(u n))) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ x : Site, d ≤ ‖point (u n+n) x‖ →
      ((2:ℝ)^(u n+n))^3 * Charge.kernel ν x / Charge.mass ν (2^(u n+n)) ≤
        1 / ((n:ℝ)+1) := by
  have ht : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
  filter_upwards [ht.eventually_lt_const hd] with n hn x hx
  have ho : x ∉ box (2^(u n)) :=
    fun he => hn.not_ge (hx.trans (inner_norm he))
  rw [div_le_iff₀ (Charge.mass_pos hν _)]
  have hp : ((2:ℝ)^(u n+n))^3 ≤ ((2:ℝ)^(u n+2*n))^3 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) _
  refine (mul_le_mul hp (Charge.kernel_le_axial_of_notMem hν ho) (Charge.kernel_nonneg hν _)
    (by positivity)).trans ((h n).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Charge.mass_mono hν (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

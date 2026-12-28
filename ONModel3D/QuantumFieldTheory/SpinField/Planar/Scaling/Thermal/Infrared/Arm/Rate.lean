module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wall

/-! Transfer the axial power to the simultaneous four-arm rate.
The inner and outer radii of the axial ratio are fixed physical
multiples of the magnification, independent of the lattice row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open Filter StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open scoped Topology

def reading (X : Row) (r : ℝ) := axial X.state (X.radius r)

/-- Axial limits required for a single choice of original rows. -/
structure Readings (L : ℕ → Row) (S : ℕ → ℝ) (Δ : ℝ) : Prop where
  band : ∀ i, (L i).β ∈ Set.Icc (betaChi / 2) betaChi
  mass : Tendsto (fun i => S i * ((L i).n * m (L i).β)) atTop (𝓝 0)
  axis : ∀ t > (0 : ℝ), Tendsto (fun i => reading (L i) (t*S i) / reading (L i) (S i))
    atTop (𝓝 (t ^ (-2*Δ)))

variable {L : ℕ → Row} {S : ℕ → ℝ} {Δ x M K : ℝ} {k d : ℕ}

private theorem compare_power (hx : 0 < x) (hΔ : Δ < 3/4) (k : ℕ) :
    (((2:ℝ)^k*x / 4)^(-2*Δ) / (512*x)^(-2*Δ))^2 <
      (2048:ℝ)^3 * ((2:ℝ)^k)^(-(4*Δ)) := by
  rw [← Real.div_rpow (by positivity) (by positivity),
    show (2:ℝ)^k*x / 4 / (512*x) = (2:ℝ)^k / 2048 by field_simp; ring,
    ← Real.rpow_mul_natCast (by positivity),
    show -2*Δ*(↑(2:ℕ) : ℝ) = -(4*Δ) by push_cast; ring,
    Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2048),
    div_inv_eq_mul, mul_comm]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)

theorem Readings.ratio (h : Readings L S Δ) (hx : 0 < x) (hΔ : Δ < 3/4) (k : ℕ) :
    ∀ᶠ i in atTop,
      (reading (L i) (2^k * (x*S i) / 4) / reading (L i) (512*(x*S i)))^2 ≤
        (2048:ℝ)^3 * ((2:ℝ)^k)^(-(4*Δ)) := by
  have hu := h.axis (2^k*x/4) (by positivity)
  have hv := h.axis (512*x) (by positivity)
  have ht := (hu.div hv (by positivity)).pow 2
  filter_upwards [ht.eventually_le_const (compare_power hx hΔ k)] with i hi
  have hn : 0 < reading (L i) (S i) := free_axial_pos (Length.in_band (h.band i)).1 _
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hn.ne'] at hi
  rw [show (2:ℝ)^k*(x*S i)/4 = 2^k*x/4*S i by ring, ← mul_assoc 512]
  exact hi

theorem Readings.short (h : Readings L S Δ) (hs : Tendsto S atTop atTop)
    (hx : 0 < x) (k : ℕ) :
    ∀ᶠ i in atTop, ((L i).radius (2^k*(x*S i)) : ℝ) * m (L i).β ≤ 1 := by
  have ht := h.mass.const_mul ((2:ℝ)^k*x)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one, hs.eventually_gt_atTop 0] with i hi hp
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity :
    0 ≤ ((L i).n : ℝ) * (2^k*(x*S i)))) (m_nonneg (Length.in_band (h.band i)))).trans ?_
  exact le_trans (le_of_eq (by ring)) hi

theorem Readings.rate (h : Readings L S Δ) (hs : Tendsto S atTop atTop)
    (hΔ : Δ < 3/4) (ha : AxialBound M d) (hM : 0 < M)
    (hK : M * (2048:ℝ)^3 ≤ K) : Magnify.Rate L S Δ K 17 := by
  intro x hx k hk
  have ht := hs.const_mul_atTop hx
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (d:ℝ),
    h.short hs hx k, h.ratio hx hΔ k] with i hi hd hm hu
  have hd' : d ≤ (L i).radius (x*S i) := Nat.le_floor
    (hd.trans (le_mul_of_one_le_left (zero_le_one.trans hi)
      (by exact_mod_cast (L i).pos)))
  refine small_mono (ha.small (h.band i) hi hk hd' hm) ?_
  refine (mul_le_mul_of_nonneg_left hu hM.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end

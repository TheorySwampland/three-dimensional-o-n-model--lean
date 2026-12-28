module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Estimate the two upper tails in the same units as the
ordinary two-point function of the endpoint pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory Finset
open NonGaussian.Relative (Clock)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {N C G A Y q η : ℝ} {k m : ℕ} {S : Finset Site} {cell : Site → Site} {F : Clock Ω}

theorem wall_fee (hm : (k:ℝ)+8 ≤ η/2 * m) (hm' : 0 < m) (hN : 1 ≤ N)
    (hc : 3*C ≤ N) (hC : 0 ≤ C) (hg : 0 ≤ G) (hη : η ≤ 1)
    (h₂ : 2 ≤ N^(η/4)) (ha : 0 < A)
    (hx : ((S.image cell).card:ℝ) ≤ N^(η/4)) (hq : 0 ≤ q) (hq' : q ≤ N^(-(2*η)))
    (hb : ∀ z ∈ S.image cell, F.power μ (tile S cell z) m ≤ C * N^3 * G * (q*A)^m) :
    F.power μ S m / (A/N^η/2)^m ≤ (1 / N^k * G) / 3 := by
  have hn := zero_lt_one.trans_le hN
  have hu := strip F μ S cell hm' hb hx (by positivity) (by positivity)
  have hv : N^(η/4) ≤ N^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith only [hη])
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans
    (charge hm hN hc hC hg hv (by positivity) (by positivity)
      (strip_price hN h₂ le_rfl ha.le hq hq'))

omit [IsFiniteMeasure μ] in
theorem cell_fee (hm : (k:ℝ)+8 ≤ η/2 * m) (hN : 1 ≤ N)
    (hc : 3*C ≤ N) (hC : 0 ≤ C) (hg : 0 ≤ G) (hη : 0 < η)
    (hy : 0 < Y) (hx : ((S.image cell).card:ℝ) ≤ N^4)
    (hb : ∀ z ∈ S.image cell, F.power μ (tile S cell z) m ≤ C * N^3 * G * Y^m) :
    (∑ z ∈ S.image cell, F.power μ (tile S cell z) m / (N^η * Y)^m) ≤ (1 / N^k * G) / 3 := by
  have hn := zero_lt_one.trans_le hN
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hu
  rw [← sum_div]
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans
    (charge hm hN hc hC hg hx (by positivity) hy.le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN (half_le_self hη.le)) hy.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

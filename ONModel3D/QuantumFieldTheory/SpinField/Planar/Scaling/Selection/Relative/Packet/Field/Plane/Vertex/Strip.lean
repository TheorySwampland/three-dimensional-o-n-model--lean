module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Normal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Below

/-! A sixth-order radial bound leaves fourth-order decay on each
horizontal layer. A positive limiting coefficient gives a matching
lower estimate after summing over the opposite half of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open QFTInfra.Foundation (Point radius)
open Filter
open scoped Topology

private theorem layer {C : ℝ} (hc : 0 ≤ C) :
    ∃ B ≥ (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ j : ℤ, j ≤ 0 → ∀ f : Tangent → ℝ,
      (∀ y, |f y| ≤ C / radius (spot t j y)^6) →
      Summable f ∧ |∑' y, f y| ≤ B / (t:ℝ)^4 := by
  obtain ⟨D,hD,h⟩ := plane_sum (p := 6) (by norm_num)
  refine ⟨C * 2^6 * D,by positivity,fun t ht j hj f hf => ?_⟩
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp := zero_lt_one.trans_le ht'
  obtain ⟨hs,hb⟩ := h t ht'
  have hm (y : Tangent) : ‖f y‖ ≤ C * 2^6 * ((t:ℝ)+‖y‖)^(-(6:ℝ)) := by
    have hr := hp.trans_le (height t hj y)
    have he : (t:ℝ) + ‖y‖ ≤ 2 * radius (spot t j y) := by
      linarith only [lower_distance t hj y,norm_nonneg j]
    rw [Real.norm_eq_abs]
    refine (hf y).trans ?_
    rw [Real.rpow_neg (by positivity),show (6:ℝ) = ↑(6:ℕ) by norm_num,
      Real.rpow_natCast,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 6) hc
    rwa [mul_pow,← mul_assoc] at hpow
  have hg := hs.mul_left (C * 2^6)
  have hsum := hg.of_norm_bounded hm
  refine ⟨hsum,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hm hg).trans ?_)
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ C*2^6)).trans_eq ?_
  rw [show (2:ℝ)-6 = -↑(4:ℕ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast,
    ← mul_assoc,div_eq_mul_inv]

theorem vertical {C : ℝ} (hc : 0 ≤ C) :
    ∃ B ≥ (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ f : Tangent → ℝ,
      (∀ y, |f y| ≤ C / radius (spot t 0 y)^6) →
      Summable f ∧ |∑' y, f y| ≤ B / (t:ℝ)^4 := by
  obtain ⟨B,hB,h⟩ := layer hc
  exact ⟨B,hB,fun t ht => h t ht 0 le_rfl⟩

theorem strip {f : Point 2 → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun x => radius x ^ 6 * f x) (comap radius atTop) (𝓝 a)) :
    ∃ K > (0:ℝ), ∀ᶠ t : ℕ in atTop,
      (∀ j ≤ (0:ℤ), Summable (fun y => f (spot t j y))) ∧
      ∀ L : ℕ, 4*t ≤ L → K / (t:ℝ)^3 ≤
        ∑ j ∈ negative L, weight L j * ∑' y, f (spot t j y) := by
  obtain ⟨K,hK,hk⟩ := below (c := (a/2)/4^6) (by positivity)
  obtain ⟨_,_,hb⟩ := layer (C := 2*a) (by positivity)
  have he := hf.eventually (Ioo_mem_nhds (show a/2 < a by linarith)
    (show a < 2*a by linarith))
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop b)] with t ht he'
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh (j : ℤ) (hj : j ≤ 0) (y : Tangent) :
      a/2 ≤ radius (spot t j y)^6 * f (spot t j y) ∧
      radius (spot t j y)^6 * f (spot t j y) ≤ 2*a := by
    have hh := hb' _ (le_trans he' (height t hj y)) _ rfl
    exact ⟨hh.1.le,hh.2.le⟩
  have hs (j : ℤ) (hj : j ≤ 0) : Summable (fun y => f (spot t j y)) := by
    refine (hb t ht j hj _ fun y => ?_).1
    have hr := hp.trans_le (height t hj y)
    rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_nonneg
      (show 0 ≤ radius (spot t j y)^6 by positivity),← abs_mul]
    exact abs_le.mpr ⟨by linarith only [ha,(hh j hj y).1],(hh j hj y).2⟩
  refine ⟨hs,fun L hL => hk t ht L hL (fun j y => f (spot t j y)) hs ?_⟩
  intro j hj y
  have hr := hp.trans_le (height t hj y)
  refine le_trans ?_ ((div_le_iff₀' (by positivity)).mpr (hh j hj y).1)
  rw [div_div,← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hr.le (upper_distance ht hj y) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

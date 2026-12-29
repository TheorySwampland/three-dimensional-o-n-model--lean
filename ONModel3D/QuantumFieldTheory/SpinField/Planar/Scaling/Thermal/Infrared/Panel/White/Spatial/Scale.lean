module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Scale

/-! # A common dilation for every admissible spatial scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Spatial (Scale colors colors_pos size size_pos)
open scoped Topology

variable {β C : ℝ}

theorem scale_gain (hC : 1 ≤ C) (hβ' : β < 3) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ {s : ℕ → ℝ}, Scale s β C → ∀ {m n : ℕ}, 1 ≤ m → k*m ≤ n →
      2 * colors * (s m / s n) * size m ≤ size n := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hβ := sub_pos.mpr hβ'
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 3).and
    (((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (2 * colors * C * 27)))).exists
  refine ⟨k,hk,?_⟩
  intro s hs m n hm hn
  have hmn : m ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hn
  have hm' : 0 < (m:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb := colors_pos
  have hc : (k:ℝ) ≤ (n:ℝ)/m := (le_div_iff₀ hm').mpr (by exact_mod_cast hn)
  have hk'' : 2 * colors * C * 27 ≤ ((n:ℝ)/m)^(3-β) :=
    le_trans hk' (Real.rpow_le_rpow (Nat.cast_nonneg k) hc hβ.le)
  have hv : size m ≤ (3*(m:ℝ))^3 := by
    have he : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) _
  calc
    _ ≤ 2 * colors * (C * ((n:ℝ)/m)^β) * (3*(m:ℝ))^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hs.ratio m n hm hmn) (by positivity)) hv
        (size_pos m).le (by positivity)
    _ = 2 * colors * C * 27 * (((n:ℝ)/m)^β * (m:ℝ)^3) := by ring
    _ ≤ ((n:ℝ)/m)^(3-β) * (((n:ℝ)/m)^β * (m:ℝ)^3) :=
      mul_le_mul_of_nonneg_right hk'' (by positivity)
    _ = (n:ℝ)^3 := by
      rw [← mul_assoc,← Real.rpow_add (div_pos hn' hm'),sub_add_cancel,
        show ((n:ℝ)/m)^(3:ℝ) = ((n:ℝ)/m)^3 by norm_num]
      field_simp
    _ ≤ size n := pow_le_pow_left₀ hn'.le (by linarith only [hn']) _

theorem gain (hC : 1 ≤ C) (hβ' : β < 3) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ {s : ℕ → ℝ}, Scale s β C → ∀ {r m n : ℕ}, 1 ≤ r → 1 ≤ m → k*m ≤ n →
      2 * colors * Equator.Window.Ramp.Budget.Trial.Spatial.weight s r n ≤
      Equator.Window.Ramp.Budget.Trial.Spatial.weight s r m := by
  obtain ⟨k,hk,h⟩ := scale_gain hC hβ'
  refine ⟨k,hk,?_⟩
  intro s hs r m n hr hm hn
  have hn' : 1 ≤ n := hm.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hn)
  have hv := h hs hm hn
  have ha := hs.positive n hn'
  have hb := hs.positive m hm
  have hc := hs.positive r hr
  have hd := size_pos m
  have he := size_pos n
  unfold Equator.Window.Ramp.Budget.Trial.Spatial.weight
  field_simp at hv ⊢
  linarith only [hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! Even for the largest allowed box the volume and cap costs have
order at most n^25. The wall loss therefore covers any prescribed
power of the scale in the probability estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

open Filter

private theorem size {n r : ℕ} (hn : (1:ℝ) ≤ n) (hr : r ≤ n^8) :
    ((box r).card:ℝ) ≤ 27 * (n:ℝ)^24 := by
  have hu : (r:ℝ) ≤ (n:ℝ)^8 := by exact_mod_cast hr
  have hv := one_le_pow₀ (n := 8) hn
  rw [PhaseDiagram.Pressure.box_card]
  push_cast
  calc
    _ ≤ (3 * (n:ℝ)^8)^3 := by gcongr; linarith only [hu,hv]
    _ = _ := by ring

theorem scale {B : ℝ} (hB : 0 ≤ B) (D P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ n^8 →
      (box r).card * (2*B + 1 + (D:ℝ)*n) + (P:ℝ)*n ≤ (n:ℝ)^120 / 2 := by
  let C : ℝ := 27 * (2*B + 1 + D) + P
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*C)] with n hn hc r hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 2*B + 1 + (D:ℝ)*n ≤ (2*B + 1 + D)*n := by
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right (by positivity) hn') _
  calc
    _ ≤ 27 * (n:ℝ)^24 * ((2*B + 1 + D)*n) + (P:ℝ)*(n:ℝ)^25 :=
      add_le_add (mul_le_mul (size hn' hr) ht (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hn' (by decide)) (Nat.cast_nonneg _))
    _ = C * (n:ℝ)^25 := by unfold C; ring
    _ ≤ (n:ℝ)^26 / 2 := by
      have ht' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^25)
      linarith only [ht']
    _ ≤ (n:ℝ)^120 / 2 := by gcongr; norm_num

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

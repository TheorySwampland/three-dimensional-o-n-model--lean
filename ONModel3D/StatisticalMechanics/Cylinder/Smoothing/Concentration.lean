module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Peak
import Mathlib.Tactic

/-! Concentration follows by separating the maximum on the closed
complement from the values on a smaller open neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory Filter

variable {N : ℕ+} {U V : Set (H N)} {a b δ : ℝ}

theorem mass_lower (hV : MeasurableSet V) (hb : 0 ≤ b) (h : ∀ g ∈ V, b ≤ raw g) (n : ℕ) :
    (haar (H N)).real V * b ^ n ≤ ∫ g : H N, raw g ^ n ∂haar (H N) := by
  have hi : Integrable (fun g : H N => raw g ^ n) (haar (H N)) :=
    ((continuous_raw N).pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans ?_ (setIntegral_le_integral (s := V) hi
    (Eventually.of_forall fun g => pow_nonneg (raw_nonneg g) n))
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrable_const _) hi.integrableOn hV fun g hg =>
    pow_le_pow_left₀ hb (h g hg) n

theorem mass_upper (hU : MeasurableSet U) (ha : 0 ≤ a) (h : ∀ g ∈ U, raw g ≤ a) (n : ℕ) :
    (∫ g in U, raw g ^ n ∂haar (H N)) ≤ a ^ n := by
  have hi : Integrable (fun g : H N => raw g ^ n) (haar (H N)) :=
    ((continuous_raw N).pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := setIntegral_mono_on hi.integrableOn (integrable_const (a ^ n)) hU
    fun g hg => pow_le_pow_left₀ (raw_nonneg g) (h g hg) n
  rw [setIntegral_const, smul_eq_mul] at he
  exact he.trans (mul_le_of_le_one_left (pow_nonneg ha n) measureReal_le_one)

theorem concentrate (hU : IsOpen U) (h1 : 1 ∈ U) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (∫ h in Uᶜ, kernel N n h ∂haar (H N)) ≤ δ := by
  by_cases h : (Uᶜ).Nonempty
  · obtain ⟨x,hx,hm⟩ := hU.isClosed_compl.isCompact.exists_isMaxOn h
      (continuous_raw N).continuousOn
    have hx1 : x ≠ 1 := by rintro rfl; exact hx h1
    obtain ⟨b, hb, hb'⟩ := exists_between (raw_lt hx1)
    have hb0 := (raw_nonneg x).trans_lt hb
    let V := {g : H N | b < raw g}
    have ho : IsOpen V := isOpen_lt continuous_const (continuous_raw _)
    have hV : 0 < (haar (H N)).real V :=
      ENNReal.toReal_pos (ho.measure_pos _ ⟨1,hb'⟩).ne' (measure_ne_top _ _)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (raw_nonneg x) hb0.le)
      ((div_lt_one hb0).mpr hb)
    filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hV hδ))] with n hn
    rw [div_pow, div_lt_iff₀ (pow_pos hb0 _), mul_right_comm] at hn
    unfold kernel
    rw [integral_const_mul, inv_mul_le_iff₀ (mass_pos N n)]
    exact ((mass_upper hU.measurableSet.compl (raw_nonneg x) (fun _ hy => hm hy) n).trans
      hn.le).trans (mul_le_mul_of_nonneg_right
        (mass_lower ho.measurableSet hb0.le (fun _ hy => le_of_lt hy) n) hδ.le)
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact Eventually.of_forall fun n => by simpa using hδ.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end

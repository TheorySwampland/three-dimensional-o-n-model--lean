module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Radial
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Finite

/-! Obtaining the two bounds of Ir4 (6) on the same row. A fixed
history has only finitely many walls. Neither its length nor its
radius threshold is held uniform in passing to the cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {H A : Dipole} {m : ℝ → ℝ → ℝ} {S : ℕ → ℝ}
  {α Δ e D B : ℝ}

theorem Limit.eventually_wall (h : Limit P G d S Q Δ e) (hm : WallBound m D)
    (hB : 0 < B) {j : ℕ} (hj : ((2:ℝ)^j)^e * level m S j ≤ B) :
    ∀ᶠ i in atTop, wall d m (S i) j ≤ 4 * B := by
  have hw : 0 < ((2:ℝ)^j)^e := by positivity
  have hh : level m S j < 2 * B / ((2:ℝ)^j)^e :=
    (lt_div_iff₀' hw).mpr (hj.trans_lt (lt_mul_of_one_lt_left hB one_lt_two))
  have hb := isBoundedUnder_of_eventually_le ((hm.row h.large j).mono fun _ hi => hi.2)
  have hu := eventually_lt_of_limsup_lt hh hb
  have ht := (h.energy.weight_limit j).eventually_lt_const (lt_mul_of_one_lt_left hw one_lt_two)
  filter_upwards [hu, ht, hm.row h.large j] with i hi hw' hmi
  refine (mul_le_mul hw'.le hi.le hmi.1 (by positivity)).trans_eq ?_
  field_simp
  ring

theorem Limit.eventually_history (h : Limit P G d S Q Δ e) (hα : 0 ≤ α)
    (hm : WallBound m D) (hB : 0 < B) (hu : ∀ j : ℕ, ((2:ℝ)^j)^e * level m S j ≤ B)
    (k : ℕ) :
    ∀ᶠ i in atTop, history α d m (S i) k ≤ 4 * B := by
  have hall : ∀ᶠ i in atTop, ∀ j ∈ Set.Iic k, wall d m (S i) j ≤ 4 * B :=
    (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => h.eventually_wall hm hB (hu j)
  filter_upwards [hall] with i hi
  refine history_le fun j hj => ?_
  have hpow : ((2:ℝ)^j / 2^k)^α ≤ 1 := Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two hj) (by positivity)) hα
  exact (mul_le_mul_of_nonneg_left (hi j hj) (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) hpow)

/-- Upper and lower bounds from a common cluster law, with constants
chosen before the starting magnification. -/
theorem start_of_transfer (hc : Compact P G d) (hα : 0 < α)
    (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) (hG : ∀ s, 0 < s → 0 < G s)
    (hm : WallBound m D) (ht : Transfer P G d m α) (hr : Coupled P G d H A α) :
    Start α d m (covariance P G H A) := by
  obtain ⟨B, hB, hu⟩ := ht.envelope hα hd hm
  obtain ⟨c, hc₀, hl⟩ := hr.eventually_pair hα hG
  refine ⟨4 * B, by positivity, c, hc₀, ?_⟩
  filter_upwards [hl] with k hk
  by_contra hbad
  obtain ⟨S, hS, hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨φ, Q, Δ, e, _, hq⟩ := hc S hS
  obtain ⟨i, hi⟩ := ((hq.eventually_history hα.le hm hB (hu _ _ _ _ hq) k).and
    (hk _ _ _ _ hq)).exists
  exact hf (φ i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

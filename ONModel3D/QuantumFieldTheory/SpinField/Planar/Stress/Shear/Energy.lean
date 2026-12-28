module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Energy.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small angular deficit on a sequence of radii

The mean value theorem gives one radius on each dyadic interval at
which the normalized deficit is controlled by the energy drop. Those
drops telescope. No integrability assumption on the deficit is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter
open scoped Topology

variable {N H L N' H' : ℝ → ℝ} {Δ C r : ℝ}

open EnergyData

theorem EnergyData.deficit_interval (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∃ s ∈ Set.Ioo (r / 2) r, L s / s ^ 6 ≤ 2 * (energy N H Δ C r - energy N H Δ C (r / 2)) := by
  have hu : Set.Icc (r / 2) r ⊆ Set.Ioc (0 : ℝ) (1 / 4) :=
    fun _ hx => ⟨(half_pos hr).trans_le hx.1, hx.2.trans hr'⟩
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope
    (energy N H Δ C) (rate N H N' H' Δ C) (half_lt_self hr)
    (h.continuousOn_energy.mono hu)
    (fun x hx => h.hasDerivAt_energy ((half_pos hr).trans hx.1) (hx.2.le.trans hr'))
  have hs₀ := (half_pos hr).trans hs.1
  have hs' := hs.2.le.trans hr'
  refine ⟨s, hs, ?_⟩
  calc
    _ = s * (L s / s ^ 7) := by field_simp
    _ ≤ s * rate N H N' H' Δ C s :=
      mul_le_mul_of_nonneg_left (h.deficit_le_rate hs₀ hs') hs₀.le
    _ ≤ r * rate N H N' H' Δ C s :=
      mul_le_mul_of_nonneg_right hs.2.le (h.rate_nonneg hs₀ hs')
    _ = _ := by rw [he, show r - r / 2 = r / 2 by ring]; field_simp

/-- At a strictly decreasing sequence of radii the normalized deficits
are summable, with one term taken at each dyadic scale. -/
theorem energy_deficit_summable (h : EnergyData N H L N' H' Δ C) :
    ∃ R : ℕ → ℝ, StrictAnti R ∧ (∀ n, 0 < R n ∧ R n ≤ 1 / 4) ∧
      Tendsto R atTop (𝓝[>] 0) ∧ Summable (fun n => L (R n) / (R n) ^ 6) := by
  let u (n : ℕ) := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
  have hu (n) : 0 < u n := by unfold u; positivity
  have hu' (n) : u n ≤ 1 / 4 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have he (n : ℕ) : u (n + 1) = u n / 2 := by unfold u; rw [pow_succ]; ring
  choose R hr hb using fun n => h.deficit_interval (hu n) (hu' n)
  have hp (n) : 0 < R n := (half_pos (hu n)).trans (hr n).1
  have hp' (n) : R n ≤ 1 / 4 := (hr n).2.le.trans (hu' n)
  have hm : StrictAnti R := strictAnti_nat_of_succ_lt fun n =>
    (hr (n + 1)).2.trans ((he n).trans_lt (hr n).1)
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa only [u, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (1 / 4 : ℝ)
  refine ⟨R, hm, fun n => ⟨hp n, hp' n⟩, tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => (hp n).le) (fun n => (hr n).2.le) ht, .of_forall hp⟩, ?_⟩
  let E (n : ℕ) := energy N H Δ C (u n)
  have hv (n) : L (R n) / R n ^ 6 ≤ 2 * (E n - E (n + 1)) := by
    unfold E
    rw [he]
    exact hb n
  refine summable_of_sum_range_le (c := 2 * E 0)
    (fun n => div_nonneg (h.atRadius _ (hp n) (hp' n)).2.2.2.2.1 (pow_nonneg (hp n).le _))
    (fun m => (Finset.sum_le_sum (fun n _ => hv n)).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (h.energy_nonneg (hu m) (hu' m))) zero_le_two

theorem energy_deficit (h : EnergyData N H L N' H' Δ C) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝[>] 0) ∧
      Tendsto (fun n => L (R n) / (R n) ^ 6) atTop (𝓝 0) := by
  obtain ⟨R, _, _, ht, hs⟩ := energy_deficit_summable h
  exact ⟨R, ht, hs.tendsto_atTop_zero⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Choose

/-! Length estimates on a logarithmic mesh. The terminal point can be
the first point outside the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter
open scoped Topology

variable {w ε H : ℕ → ℝ} {c C δ : ℝ} {good : ℕ → Prop}

/-- Sum the energy increments, using the last starting point to bound
the terminal energy. Only the background error requires a whole tail. -/
theorem sum_le_of_control {a b : ℕ} (hab : a < b)
    (hε : ∀ i, 0 ≤ ε i) (hc : 0 < c) (hC : 0 < C)
    (hs : Summable (fun i => ε i ^ δ))
    (h : ∀ i ∈ Finset.Ico a b, Control w ε H c C δ i) :
    ∑ i ∈ Finset.Ico a b, w i ≤
      C * (w a ^ δ + w (b - 1) ^ δ + ∑' k, ε (k + a) ^ δ) / c := by
  have ha := (h a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)).2.1
  have hb := (h (b - 1) (Finset.mem_Ico.mpr
    ⟨Nat.le_sub_one_of_lt hab, Nat.sub_lt (Nat.zero_lt_of_lt hab) Nat.one_pos⟩)).2.2
  rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt hab)] at hb
  have ht : ∑ i ∈ Finset.Ico a b, ε i ^ δ ≤ ∑' k, ε (k + a) ^ δ := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm a]
    exact (hs.comp_injective (add_left_injective a)).sum_le_tsum _
      (fun _ _ => Real.rpow_nonneg (hε _) _)
  apply (le_div_iff₀' hc).mpr
  calc
    _ = ∑ i ∈ Finset.Ico a b, c * w i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.Ico a b, (H (i + 1) - H i + C * ε i ^ δ) :=
      Finset.sum_le_sum fun i hi => (h i hi).1
    _ = H b - H a + C * ∑ i ∈ Finset.Ico a b, ε i ^ δ := by
      rw [Finset.sum_add_distrib, Finset.sum_Ico_sub H hab.le, Finset.mul_sum]
    _ ≤ C * (w a ^ δ + w (b - 1) ^ δ) + C * ∑' k, ε (k + a) ^ δ := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ht hC.le)
      rw [mul_add, sub_eq_add_neg, add_comm (H b)]
      exact add_le_add ((neg_le_abs _).trans ha) ((le_abs_self _).trans hb)
    _ = _ := (mul_add _ _ _).symm

/-- The two endpoint costs and the summable error tail vanish together,
uniformly in the number of steps before exit. -/
theorem short_of_control (hw : ∀ i, 0 ≤ w i) (hε : ∀ i, 0 ≤ ε i)
    (hw0 : Tendsto w atTop (𝓝 0)) (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (hs : Summable (fun i => ε i ^ δ))
    (h : ∀ᶠ i in atTop, good i → Control w ε H c C δ i) : Short w good := by
  intro a b ha hab hg
  have hb : Tendsto (fun n => b n - 1) atTop atTop :=
    tendsto_atTop_mono' atTop (hab.mono fun _ hn => Nat.le_sub_one_of_lt hn) ha
  have hp := hw0.rpow_const (Or.inr hδ.le)
  rw [Real.zero_rpow hδ.ne'] at hp
  have ht := (tendsto_sum_nat_add fun i => ε i ^ δ).comp ha
  have hlim := ((((hp.comp ha).add (hp.comp hb)).add ht).const_mul C).div_const c
  rw [zero_add, zero_add, mul_zero, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun i _ => hw i) ?_ hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [ha.eventually (eventually_ge_atTop N), hab, hg] with n hn hn' hgn
  exact sum_le_of_control hn' hε hc hC hs fun i hi =>
    hN i (hn.trans (Finset.mem_Ico.mp hi).1) (hgn i hi)

/-- Once all late steps stay in the chart, every long enough tail has
arbitrarily small partial sums, so the total cost is finite. -/
theorem Short.summable (h : Short w good) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ᶠ i in atTop, good i) : Summable w := by
  refine (summable_iff_not_tendsto_nat_atTop_of_nonneg hw).mpr fun hdiv => ?_
  choose b hnb hb using fun n =>
    exists_lt_of_tendsto_atTop hdiv (n + 1) (1 + ∑ i ∈ Finset.range n, w i)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  have hsmall := h id b tendsto_id (Eventually.of_forall hnb) <| by
    filter_upwards [eventually_ge_atTop N] with n hn i hi
    exact hN i (hn.trans (Finset.mem_Ico.mp hi).1)
  obtain ⟨n, hn⟩ := (hsmall.eventually_lt_const zero_lt_one).exists
  rw [id_eq, Finset.sum_Ico_eq_sub w (Nat.le_of_succ_le (hnb n))] at hn
  exact (lt_sub_iff_add_lt.mpr (hb n)).not_ge hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

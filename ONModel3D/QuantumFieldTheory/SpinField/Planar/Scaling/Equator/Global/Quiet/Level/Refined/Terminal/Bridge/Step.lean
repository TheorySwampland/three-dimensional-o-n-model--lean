module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Almost every initial spacing eventually avoids the entire fixed coordinate grid at matching levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

open Refined.Dyadic (bad bad_measure bad_of_near)

private def multiples (v : ℝ) (n : ℕ) :=
  (Finset.range (⌊(12:ℝ)*2^n⌋₊+1)).filter fun (k : ℕ) => 0 < k ∧ (k:ℝ)*step v n ≤ 12

private theorem count (v : ℝ) (n : ℕ) :
    ((multiples v n).card:ℝ) ≤ 13*2^n := by
  unfold multiples
  refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (show (0:ℝ) ≤ 12*2^n by positivity),
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]

private def unsafeSet (v : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ k ∈ multiples v n, bad (k*step v n) n

private theorem estimate (hv : 0 < v) (n : ℕ) :
    volume (unsafeSet v n) ≤ ENNReal.ofReal (13*14*32*(1/2)^n) := by
  have he (k : ℕ) (hk : k ∈ multiples v n) :
      volume (bad (k*step v n) n) ≤ ENNReal.ofReal (14*32*(1/4)^n) := by
    obtain ⟨hp,hu⟩ := (Finset.mem_filter.mp hk).2
    have ht := Dyadic.pos hv n
    refine (bad_measure (by positivity) n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)
  refine (measure_biUnion_finset_le (μ := volume) (multiples v n)
    (fun k => bad (k*step v n) n)).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (count v n) (by positivity)).trans_eq ?_
  rw [show (1:ℝ)/2 = 2*(1/4) by norm_num,mul_pow]
  ring

theorem safe (hv : v ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ u : ℝ, u ∈ Ioo (1:ℝ) 2 → ∀ᶠ n in atTop, Safe (step u n) (step v n) := by
  have hs : Summable fun n : ℕ => 13*14*32*(1/2:ℝ)^n :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).mul_left _
  have h := ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    (tsum_le_tsum (estimate (zero_lt_one.trans hv.1))))
  filter_upwards [h] with t ht hu
  filter_upwards [ht,(Dyadic.tends (zero_lt_one.trans hu.1)).eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with n hn ha k hk hK j hj
  have hi : k ∈ multiples v n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),hk,hK⟩
    rw [step,← mul_div_assoc] at hK
    exact (le_mul_of_one_le_right (Nat.cast_nonneg k) hv.1.le).trans
      ((div_le_iff₀ (by positivity)).mp hK)
  exact le_of_not_gt fun he => hn (mem_iUnion₂.mpr ⟨k,hi,bad_of_near hu ha hj he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end

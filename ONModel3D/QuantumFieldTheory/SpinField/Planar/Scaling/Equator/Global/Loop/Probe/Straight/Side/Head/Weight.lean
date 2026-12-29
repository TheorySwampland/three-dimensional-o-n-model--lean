module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Charge

/-! A geometric sum of retained angles majorizes the twelfth power
weight. The remainder may be bounded by a fixed local contact charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

theorem decay (hz : exp z ≤ 1/2000000) (j : ℕ)
    (hθ : 0 < θ) (ha : θ ≤ opening z j / 2) :
    Sector.growth θ ≤ (1/2:ℝ)^(j+1) := by
  have hz' : z ≤ -12 := by
    rw [← exp_le_exp,exp_neg]
    refine hz.trans (one_div_le_one_div_of_le (exp_pos _) ?_ |>.trans_eq (one_div _))
    have h : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
    have hi := pow_le_pow_left₀ (exp_pos _).le h 12
    rw [←exp_natCast_mul] at hi
    norm_num at hi
    exact hi.trans (by norm_num)
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  refine (rpow_le_rpow hθ.le (ha.trans (half_le_self (exp_pos _).le))
    (by norm_num : (0:ℝ) ≤ 1/12)).trans ?_
  rw [opening,rpow_def_of_pos (exp_pos _),log_exp,Window.aperture]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le he (j+1))
  rw [← exp_natCast_mul,exp_le_exp,Nat.cast_succ]
  linarith only [hz', Nat.cast_nonneg (α := ℝ) j]

theorem cover (hz : exp z ≤ 1/2000000) (hθ : θ ∈ Ioc (0:ℝ) 1) (m : ℕ) :
    Sector.growth θ ≤
      (∑ i ∈ Finset.range m, (1/2:ℝ)^i * (Ioi (opening z i / 2)).indicator
        (fun _ => (1:ℝ)) θ) + (1/2:ℝ)^m := by
  induction m with
  | zero => simpa using Sector.growth_le_one hθ
  | succ m ih =>
    rw [Finset.sum_range_succ,add_assoc]
    by_cases hh : opening z m / 2 < θ
    · rw [indicator_of_mem (show θ ∈ Ioi (opening z m/2) from hh),mul_one]
      exact ih.trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
    rw [← add_assoc]
    refine (decay hz m hθ.1 (le_of_not_gt hh)).trans (le_add_of_nonneg_left ?_)
    refine add_nonneg (Finset.sum_nonneg fun _ _ => ?_) ?_ <;>
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Integral

/-! Integrate the rank lower bound only above the chosen tangential threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along point position)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {x : ι → Site} {Y V X : ℝ}
  {E : Finset ι} {c : Fin 3}

open Table.Position
open Cumulant.Count (rows offset Index)
open MeasureTheory

variable [Fintype ι] {u L : ℝ}

def charge (X : ℝ) (x : ι → Site) :=
  energy (rows (normal ι)) (offset (normal ι) 0) X (position x)

omit [DecidableEq ι] in
theorem energy_lower (hx : 1 ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : L ≤ level x (X^u)) :
    (1-u)*Real.log X * L ≤ charge X x := by
  let T := Real.log X
  let F := fun t : ℝ => (level x (Real.exp t) : ℝ)
  have ht : 0 ≤ T := Real.log_nonneg hx
  have hv : 0 ≤ u*T := mul_nonneg hu ht
  have hw := mul_le_of_le_one_left ht hu'
  have hm : Monotone F := fun _ _ h => Nat.cast_le.mpr
    (rankAt_mono _ _ _ (Real.exp_le_exp.mpr h))
  have h₀ : L ≤ F (u*T) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < X),mul_comm] at h
    exact h
  have hi := intervalIntegral.integral_mono_on hw (intervalIntegrable_const (c := L))
    (hm.intervalIntegrable (μ := volume) (a := u*T) (b := T)) (fun _ h => h₀.trans (hm h.1))
  rw [charge,energy,Table.Layer.integral_log hx]
  change _ ≤ ∫ t in (0:ℝ)..T, F t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable (μ := volume) (a := 0) (b := u*T))
    (hm.intervalIntegrable (μ := volume) (a := u*T) (b := T))]
  refine le_add_of_nonneg_of_le (Table.Layer.integral_nonneg_of (fun t => Nat.cast_nonneg _) hv)
    (le_trans (le_of_eq ?_) hi)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  unfold T
  ring

def alpha : ℝ := 1-1/10^9

theorem alpha_pos : 0 < alpha := by norm_num [alpha]
theorem alpha_lt : alpha < 1 := by norm_num [alpha]

def price (X : ℝ) (x : ι → Site) := Real.exp (alpha * charge X x)

omit [DecidableEq ι] in
theorem price_pos (X : ℝ) (x : ι → Site) : 0 < price X x := Real.exp_pos _

omit [DecidableEq ι] in
theorem price_lower (hx : 1 ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : L ≤ level x (X^u)) {a b : ℝ} (he : a ≤ alpha * ((1-u)*L) + b) :
    X^a ≤ price X x * X^b := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [price,Real.rpow_def_of_pos hx₀,Real.rpow_def_of_pos hx₀,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    have h₁ := mul_le_mul_of_nonneg_left he (Real.log_nonneg hx)
    have h₂ := mul_le_mul_of_nonneg_left (energy_lower hx hu hu' h) alpha_pos.le
    linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

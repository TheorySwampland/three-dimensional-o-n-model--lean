module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ChangeProduct

/-! Substitution of the finite exponential jets, by ordinary products on the all-moment core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Estimates hk)
    (x y : Series ι (regular hk)) {a b : ι → MvPowerSeries ι ℝ}

theorem motion_power (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i) (m : ℕ) :
    change b (operate ((generator (fun d => Series.term d x))^m) y) =
      operate ((generator (fun d => Series.term d (change b x)))^m) (change b y) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,operate_one,operate_one]
  | succ m ih =>
    rw [pow_succ',pow_succ',operate_mul,operate_mul]
    exact (change_blend ha hb hab hba x _).trans (congrArg (blend (change b x)) ih)

omit [Fintype ι] in
theorem jet_action (N : ℕ) (d : ι →₀ ℕ) :
    Series.term d (operate (jet (fun c => Series.term c x) N) y) =
      ∑ n ∈ range (N+1), ((n.factorial:ℝ)⁻¹) • Series.term d
        (operate ((generator (fun c => Series.term c x))^n) y) := by
  simp only [jet,operate,lift_term,map_sum,LinearMap.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun a _ => rfl

omit [DecidableEq ι] in
theorem change_term (b : ι → MvPowerSeries ι ℝ) (x : Series ι (regular hk)) (d : ι →₀ ℕ) :
    Series.term d (change b x) =
      ∑ c ∈ cutoff d, coeff d (c.prod fun i j => b i ^ j) • Series.term c x := rfl

theorem motion_jet (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i) (N : ℕ) :
    change b (operate (jet (fun c => Series.term c x) N) y) =
      operate (jet (fun c => Series.term c (change b x)) N) (change b y) := by
  apply Series.ext
  intro d
  rw [change_term,jet_action]
  simp_rw [jet_action,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← motion_power x y ha hb hab hba,change_term,smul_sum]
  exact sum_congr rfl fun c _ => smul_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

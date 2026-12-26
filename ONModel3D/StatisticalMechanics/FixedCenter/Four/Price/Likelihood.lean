module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Extra
import Mathlib.Tactic

/-! Comparison with a zero Gaussian mean in at most two added observations.
The reference density will cancel under integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise Finset

variable {T : Type} [DecidableEq T] {S R : Finset T}

def logShift (S : Finset T) (Y : T → ℝ) (x : S → ℝ) :=
  ∑ i : S, (x i * Y i - (Y i)^2/2)

def base (h : S ⊆ R) (x : R → ℝ) :=
  phi R 0 x / phi S 0 (project h x)

omit [DecidableEq T] in
theorem base_pos (h : S ⊆ R) (x : R → ℝ) : 0 < base h x :=
  div_pos (phi_pos _ _ _) (phi_pos _ _ _)

omit [DecidableEq T] in
theorem phi_logShift (S : Finset T) (Y : T → ℝ) (x : S → ℝ) :
    phi S Y x = phi S 0 x * Real.exp (logShift S Y x) := by
  rw [phi_formula,phi_formula,logShift,Real.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Real.exp_add, Pi.zero_apply]
  congr 2
  ring

theorem logShift_diff (h : S ⊆ R) (Y : T → ℝ) (x : R → ℝ) :
    logShift R Y x - logShift S Y (project h x) =
      ∑ i ∈ added S R, (x i * Y i - (Y i)^2/2) := by
  let f (i : R) := x i * Y i - (Y i)^2/2
  have he : logShift S Y (project h x) = ∑ i ∈ univ.filter (fun i : R => (i:T) ∈ S), f i := by
    refine sum_bij (fun i _ => ⟨i.val,h i.property⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun i _ => mem_filter.mpr ⟨mem_univ _,i.property⟩
    · exact fun i _ j _ he => Subtype.ext (congrArg (fun a : R => (a : T)) he)
    exact fun i hi => ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
  rw [he,sub_eq_iff_eq_add,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ f).symm

theorem abs_logShift_diff (h : S ⊆ R) (hc : (R \ S).card ≤ 2)
    {Y : T → ℝ} (hu : ∀ i, |Y i| ≤ 1) (x : R → ℝ) :
    |logShift R Y x - logShift S Y (project h x)| ≤ extra S R x + 1 := by
  rw [logShift_diff, extra_eq]
  have hx (i : R) : |x i * Y i - (Y i)^2/2| ≤ |x i| + 1/2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr (hu i)) (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hx i)).trans ?_)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul]
  have hb : ((added S R).card : ℝ) ≤ 2 := by exact_mod_cast (card_added_le S R).trans hc
  linarith only [hb]

theorem compare_phi (h : S ⊆ R) (hc : (R \ S).card ≤ 2)
    {Y : T → ℝ} (hu : ∀ i, |Y i| ≤ 1) (x : R → ℝ) :
    base h x * phi S Y (project h x) ≤ Real.exp (extra S R x + 1) * phi R Y x ∧
    phi R Y x ≤ base h x * Real.exp (extra S R x + 1) * phi S Y (project h x) := by
  have ha := abs_le.mp (abs_logShift_diff h hc hu x)
  have he : base h x * phi S Y (project h x) =
      phi R 0 x * Real.exp (logShift S Y (project h x)) := by
    rw [base, phi_logShift S Y, ← mul_assoc, div_mul_cancel₀ _ (phi_pos _ _ _).ne']
  rw [mul_right_comm (base h x), he, phi_logShift R Y, mul_left_comm (Real.exp _) (phi R 0 x),
    ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha.1]))
    (phi_nonneg _ _ _), mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [ha.2])) (phi_nonneg _ _ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Truncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A term containing one unknown coefficient of order below n pays
at least d+1-n powers of the radius at degree d. A term containing
two pays at least 2r. The minimum of these requirements is subadditive
and reaches r+k+1 at the degree r+n+k of the defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal Selection.Linear

variable {r k n N : ℕ} {ρ θ : ℝ}

def shift (r k n d : ℕ) : ℕ :=
  if d < r then d else min (r+k+1) (max r (d+1-n))

theorem shift_le (r k : ℕ) (hn : 0 < n) (d : ℕ) : shift r k n d ≤ d := by
  unfold shift
  split <;> omega

theorem shift_weight (hkr : k < r) (hn : 0 < n) : Weight (shift r k n) := by
  have low (j : ℕ) (hj : j < r) : shift r k n j = j := by rw [shift,ite_eq_left hj]
  have high (j : ℕ) (hj : ¬ j < r) :
      shift r k n j = min (r+k+1) (max r (j+1-n)) := by rw [shift,ite_eq_right hj]
  have hcap (d) (hd : r ≤ d) : r ≤ shift r k n d ∧ shift r k n d ≤ r+k+1 := by
    rw [shift,ite_eq_right (not_lt.mpr hd)]
    exact ⟨le_min (by omega) (le_max_left _ _),min_le_left _ _⟩
  have hi (i j) : shift r k n (i+j) ≤ i + shift r k n j := by
    by_cases hj : j < r
    · rw [low j hj]
      exact shift_le _ _ hn _
    have hr : ¬ i+j < r := by omega
    rw [high j hj,high (i+j) hr]
    by_cases hl : r+k+1 ≤ max r (j+1-n)
    · rw [min_eq_left hl]
      exact (min_le_left _ _).trans (Nat.le_add_left _ _)
    rw [min_eq_right (le_of_not_ge hl)]
    apply le_trans (min_le_right _ _)
    apply max_le
    · exact (le_max_left _ _).trans (Nat.le_add_left _ _)
    exact (show i+j+1-n ≤ i+(j+1-n) by omega).trans (Nat.add_le_add le_rfl (le_max_right _ _))
  constructor
  · exact Nat.eq_zero_of_le_zero (shift_le _ _ hn 0)
  intro i j
  by_cases h : i < r
  · rw [low i h]
    exact hi i j
  by_cases g : j < r
  · rw [Nat.add_comm i j,add_comm (shift r k n i),low j g]
    exact hi j i
  exact (hcap (i+j) (by omega)).2.trans ((show r+k+1 ≤ r+r by omega).trans
    (Nat.add_le_add (hcap i (by omega)).1 (hcap j (by omega)).1))

theorem shift_order (r k n : ℕ) : shift r k n (r+n+k) = r+k+1 := by
  unfold shift
  split <;> omega

def envelope (ρ : ℝ) (x : Series) : Scalar :=
  PowerSeries.mk fun d => ‖coeff d x‖ * ρ^d

theorem coeff_envelope (ρ : ℝ) (x : Series) (d : ℕ) :
    coeff d (envelope ρ x) = ‖coeff d x‖ * ρ^d := coeff_mk _ _

theorem envelope_positive (hρ : 0 ≤ ρ) (x : Series) : Positive (envelope ρ x) := by
  intro d
  rw [coeff_envelope]
  positivity

theorem envelope_center {x : Series} (hx : constantCoeff x = 0) :
    constantCoeff (envelope ρ x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_envelope,coeff_zero_eq_constantCoeff_apply,
    hx,norm_zero,zero_mul]

theorem envelope_bound (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (x : Series) {d j : ℕ} (hj : j ≤ d) :
    ‖coeff d x‖ * (θ*ρ)^d ≤ θ^j * coeff d (envelope ρ x) := by
  rw [mul_pow,mul_left_comm,coeff_envelope]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.1 hθ.2 hj) (by positivity)

theorem shifted_product (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    {x : Series} (hx : X^r ∣ x) (v : Series) (hn : n ≤ N) (k d : ℕ) :
    ‖coeff d (x * part n v)‖ * (θ*ρ)^d ≤
      θ^(shift r k n d) * coeff d (envelope ρ x * envelope (θ*ρ) (part N v)) := by
  have hθρ := mul_nonneg hθ.1 hρ
  rw [coeff_mul,coeff_mul,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hθρ _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have hd : b.1 + b.2 = d := Finset.mem_antidiagonal.mp hb
  have hz : 0 ≤ θ^(shift r k n d) * (coeff b.1 (envelope ρ x) *
      coeff b.2 (envelope (θ*ρ) (part N v))) := mul_nonneg (pow_nonneg hθ.1 _)
        (mul_nonneg (envelope_positive hρ _ _) (envelope_positive hθρ _ _))
  by_cases hl : b.1 < r
  · rw [X_pow_dvd_iff.mp hx _ hl,zero_mul,norm_zero,zero_mul]
    exact hz
  by_cases hu : b.2 < n
  · have hs : shift r k n d ≤ b.1 := by unfold shift; split <;> omega
    rw [norm_mul,coeff_part,ite_eq_left hu,coeff_envelope _ (part N v),coeff_part,
      ite_eq_left (hu.trans_le hn),← mul_assoc]
    have he := envelope_bound hρ hθ x hs
    calc
      _ = (‖coeff b.1 x‖ * (θ*ρ)^b.1) * (‖coeff b.2 v‖ * (θ*ρ)^b.2) := by
        rw [← hd,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  rw [coeff_part,ite_eq_right hu,mul_zero,norm_zero,zero_mul]
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-degree moments on the complete path, before the scale
is inserted. These estimates allow the relative comparison to be
recovered after a further marginal or common randomization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open PowerSeries Finset Filter Real
open Meet.Sparse

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Axis (H s)} {B : ℕ}

theorem quarter (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, ((H s).length : ℝ) ≤ Meet.window a s ^ B)
    {K : ℝ} (hK : 0 < K) (d : ℕ) :
    ∀ᶠ s in l, K * ((H s).length + 1:ℝ)^d * √(√(a s)) ≤ 1 := by
  have he := Thread.log_power ha (B*d) (by norm_num : (0:ℝ) < 1/4)
    (inv_pos.mpr (by positivity : 0 < K*2^d))
  filter_upwards [ha.pos, ha.large, hl, he] with s hs hw hn ht
  have hs' : √(√(a s)) = a s ^ (1/4:ℝ) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hs.le]
    norm_num
  have hb : ((H s).length + 1 : ℝ) ≤ 2 * Meet.window a s ^ B := by
    linarith only [hn, one_le_pow₀ (n := B) hw]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb d) hK.le)
    (sqrt_nonneg _)).trans ?_
  rw [mul_pow, ← pow_mul, hs', ← mul_assoc, mul_assoc (K*2^d)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

/-- At any prefix the coefficient moment loses only a fixed polynomial
in the number of steps. This leaves a half power for the full record. -/
theorem Source.full_moment (h : Source l a H v B) (ha : Meet.PositiveScale l a) (j p : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ (H s).length,
      ∑ x ∈ (H s).law.atoms, (H s).law.q x * |coeff j ((v s).full x i)|^p ≤ (√(a s))⁻¹ := by
  let d := (j+1)*p
  let K := (3:ℝ)^(d+1) * (j+1:ℝ)^(d+1)
  have hk : 0 < K := by unfold K; positivity
  have hc := (eventually_all_finset (range (j+1))).mpr fun t _ => h.coefficient t d
  have hu := quarter ha h.length (by positivity : 0 < (2:ℝ)^d * K) (d+1)
  filter_upwards [ha.pos, hc, hu, h.normalized] with s hs hm hcost hn
  intro i hi
  have hr : Thread.Rows (H s).law.atoms (H s).law.q (v s).rows realNorm (H s).length j 1 d
      (K * (√(√(a s)))⁻¹) := by
    intro y hy
    exact Axis.row_moment (fun l t ht => hm t ht y hy l)
  have he := hr.prefix (H s).law.right hn le_rfl hi (le_refl j)
  simp only [realNorm_eq] at he
  refine he.trans ?_
  let x := √(√(a s))
  have hx := sqrt_pos.mpr (sqrt_pos.mpr hs)
  have heq : (√(a s))⁻¹ = x⁻¹ * x⁻¹ := by
    rw [← mul_inv, show x*x = √(a s) from mul_self_sqrt (sqrt_nonneg _)]
  rw [heq]
  have hlast := mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr hcost |>.trans_eq (one_div _))
    (inv_nonneg.mpr hx.le)
  refine le_trans ?_ hlast
  unfold d
  exact le_of_eq (by ring)

theorem Source.positive (h : Source l a H v B) (ha : Meet.PositiveScale l a) (i d : ℕ) :
    ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x *
      |Meet.Sparse.coefficient ((v s).path (a s)) (i+1) x / a s| ^ d ≤ (√(a s))⁻¹ := by
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h.full_moment ha (i+1) d]
    with s hs hu hm
  refine le_trans (sum_le_sum fun x hx => ?_) (hm _ le_rfl)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) ((H s).law.right x hx)
  rw [Meet.Sparse.coefficient]
  simp only [Axis.path, coeff_embed, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  rw [pow_succ, mul_right_comm, mul_div_cancel_right₀ _ hs.ne', abs_mul, abs_of_pos (pow_pos hs _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.le hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

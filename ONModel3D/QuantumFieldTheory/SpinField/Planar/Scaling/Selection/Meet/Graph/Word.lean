module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-radius and endpoint bounds for slots representing magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Real Asymptotics

/-- The scalar word after the actual displacement has been inserted,
before any truncation order is chosen. -/
def magnetic (t : Table) (z B : ℝ) : Slot where
  series := PowerSeries.mk t.term
  prediction := t.prediction
  actual := z
  cost := 2 * (2*B) ^ (t.legs.card+1)

variable {ι : Type*} {l : Filter ι} {a z : ι → ℝ} {t : ι → Table} {L B : ℝ}

theorem zero_bound {t : Table} (h : t.Second B) :
    |t.term 0| ≤ (2*B) ^ (t.legs.card+1) := by
  have hm : t.moment 0 1 (4*0) ≤ 1^2 := by
    simpa [Table.moment] using h.actual.mass
  simpa using term_bound h le_rfl hm

theorem word_growth (ha : PositiveScale l a) (h : Window l a t L B) (z : ι → ℝ) :
    Growth l a (fun s => magnetic (t s) (z s) B) := by
  apply growth ha
  · filter_upwards [h.second] with s hs
    simp only [magnetic, coeff_mk]
    exact (zero_bound hs).trans_eq (by ring)
  intro j
  let d := j+1
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h.second,
    h.moment d (4*d)] with s hp hu hs hm
  have hr := Real.sqrt_pos.mpr hp
  have hr' : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have ht : (t s).moment d (√(a s))⁻¹ (4*d) ≤ (√(a s))⁻¹ ^ 2 := by
    rwa [inv_pow, Real.sq_sqrt hp.le, ← one_div (a s), le_div_iff₀ hp]

  have hb := term_bound hs ((one_le_inv₀ hr).mpr hr') ht
  rw [inv_pow, Real.sq_sqrt hp.le, inv_pow, Real.sqrt_inv,
    inv_mul_le_iff₀ (pow_pos hp _), mul_left_comm, le_inv_mul_iff₀
      (Real.sqrt_pos.mpr hr)] at hb
  simp only [magnetic, coeff_mk]
  rw [mul_comm _ (√(√(a s)))]
  apply hb.trans
  have hh := zero_le_one.trans h.one
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
    (pow_nonneg hp.le d))

theorem word_control (ha : PositiveScale l a) (h : Window l a t L B) (z : ι → ℝ) :
    Control l a (fun s => magnetic (t s) (z s) B) := by
  refine ⟨(word_growth ha h z).bounded, ?_⟩
  intro R
  filter_upwards [h.bound ha (R+1)] with m hm
  filter_upwards [extra_power ha (isBigO_abs_left.mpr hm)] with s hs
  simp only [magnetic, WordJet.read, coeff_mk]
  rwa [abs_sub_comm]

theorem prediction_bound {t : Table} {z K c : ℝ} {J : ℕ}
    (h : Marker.Restored t z J B K c) (hb : 1 ≤ B) :
    |t.prediction| ≤ (2*B) ^ t.legs.card := by
  have hp : 0 ≤ B := zero_le_one.trans hb
  have hs : ∑ x ∈ t.atoms, t.p x * |t.target x| ^ 2 ≤ ((2*B)^t.legs.card)^2 := by
    simp only [sq_abs]
    exact h.subword _ Subset.rfl
  have h₁ := first_moment (Z := fun x => |t.target x|) (by positivity : 0 ≤ (2*B)^t.legs.card)
    zero_le_one t.p_nonneg (by simpa only [one_pow] using h.subword.mass) hs
  rw [one_mul] at h₁
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) h₁)
  exact sum_congr rfl fun x hx => by rw [abs_mul, abs_of_nonneg (t.p_nonneg x hx)]

/-- Both slot bounds for a word, using the stationary estimate and the
actual expansion on exactly the same last rings. -/
theorem word_slot {D : ℕ} {K c : ℝ}
    (ha : PositiveScale l a) (h : Marker.Word l a D t z L B K c) :
    Control l a (fun s => magnetic (t s) (z s) (2*B)) ∧
    ∀ᶠ s in l, |(t s).prediction| ≤ (magnetic (t s) (z s) (2*B)).cost ∧
      |z s - (t s).prediction| ≤
        exp (L * log (2*B*(1+K)) * window a s - c * depth a D s) := by

  refine ⟨word_control ha h.terminal z, ?_⟩
  filter_upwards [h.recovery, h.length] with s hs hl
  have hb : 1 ≤ 2*B := by linarith only [h.base]
  constructor
  · apply (prediction_bound hs h.base).trans
    change _ ≤ 2 * (2*(2*B)) ^ ((t s).legs.card+1)
    have hn := zero_le_one.trans hb
    refine le_trans (pow_le_pow_right₀ hb (Nat.le_succ _)) ?_
    exact (pow_le_pow_left₀ hn (le_mul_of_one_le_left hn (by norm_num : (1:ℝ) ≤ 2)) _).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hk := one_le_mul_of_one_le_of_one_le hb (le_add_of_nonneg_right h.cost)
  have hu := mul_le_mul_of_nonneg_right hl (log_nonneg hk)
  rw [mul_right_comm L] at hu
  have ht := Real.exp_le_exp.mpr hu
  rw [Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hk)] at ht
  rw [abs_sub_comm]
  apply hs.ordinary.trans
  rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

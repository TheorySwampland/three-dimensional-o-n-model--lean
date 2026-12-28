module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Accumulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Close
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Evaluate the sums over the one to four independent retained
positions. The first and the second powers are on the same ordinary
and two-chain marginals as in the original problem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open NonGaussian.Bridge Chain Finset
open Scaling.Thermal.Length.Arrival (four)

variable {I E α : Type} (D : Finset α) (P : α → I)

def total (k : ℕ) (F : List I → ℝ) :=
  ∑ z : Fin k → ↥D, F (List.ofFn (fun j => P (z j)))

theorem total_zero (F : List I → ℝ) : total D P 0 F = F [] := by
  simp [total]

theorem total_succ (k : ℕ) (F : List I → ℝ) :
    total D P (k+1) F = ∑ i ∈ D, total D P k (fun L => F (P i :: L)) := by
  unfold total
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ↥D)),
    Fintype.sum_prod_type,← Finset.sum_coe_sort D]
  simp only [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem turn (f : α → α → α → ℝ) :
    (∑ x ∈ D, ∑ z ∈ D, ∑ a ∈ D, f x z a) =
      ∑ a ∈ D, ∑ z ∈ D, ∑ x ∈ D, f x z a := by
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem turn_four (f : α → α → α → α → ℝ) :
    (∑ x ∈ D, ∑ z ∈ D, ∑ a ∈ D, ∑ b ∈ D, f x z a b) =
      ∑ a ∈ D, ∑ b ∈ D, ∑ x ∈ D, ∑ z ∈ D, f x z a b := by
  refine Eq.trans (turn D fun x z a => ∑ b ∈ D, f x z a b) ?_
  exact sum_congr rfl fun a _ => turn D (fun z x b => f x z a b)

variable [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    {q : I → ℝ} (y v : I) (b g : ℝ)

theorem total_one :
    total D P 1 (payment G q y v b g) = diagonal G q D P y v / b := by
  simp only [total_succ,total_zero,payment,diagonal,Finset.sum_div]

variable {b g}

theorem total_two (b : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (hg : 0 < g) :
    total D P 2 (payment G q y v b g) ≤ 2 * pairs G q D P y v / g := by
  simp only [total_succ,total_zero,payment,List.length_nil,List.take_zero,pow_zero,mul_one,
    ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hg.le
  have h : (∑ x ∈ D, ∑ z ∈ D, core G q y v (P x) (P z) [] []) ≤ pairs G q D P y v :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => core_empty G _ _ _ _ hq hu
  simp only [sum_add_distrib,two_mul]
  exact add_le_add h (sum_comm.le.trans h)

theorem total_three (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g) :
    total D P 3 (payment G q y v b g) ≤ coupled G q D P y v (clock q D P) / (g*b) := by
  simp only [total_succ,total_zero,payment,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,Nat.zero_add,pow_one,← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hg.le hb.le)
  rw [turn]
  refine sum_le_sum fun a _ => sum_le_sum fun z _ => ?_
  simp only [sum_add_distrib,core_flip G y v (P z)]
  exact add_le_add (core_one_total G D P y v (P a) (P z) hq hu)
    (core_one_total G D P v y (P a) (P z) hq hu)

theorem total_four (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g) :
    total D P 4 (payment G q y v b g) ≤
      4 * coupled G q D P y v (fun r => (clock q D P r)^2) / (g*b^2) := by
  simp only [total_succ,total_zero,payment,List.length_cons,List.length_nil,List.take_succ_cons,
    List.take_zero,← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [turn_four]
  have he (F) : coupled G q D P v y F = coupled G q D P y v F :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_comm _ _
  have h := core_four_total G D P y v hq hu
  have h' := core_four_total G D P v y hq hu
  rw [he] at h'
  have he' (x z a d : I) : core G q y v z x [x,z] [a,d] =
      core G q v y x z [x,z] [a,d] := core_flip G _ _ _ _ _ _
  simp only [he',sum_add_distrib]
  exact (add_le_add h h').trans_eq (by ring)

end

section
open NonGaussian.Bridge Chain

variable {I E α : Type} {M w c b g R K : ℝ}

private theorem ordinary {u : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (hr : 1 ≤ R) (hk : 0 ≤ K) (h : u ≤ 2*M*K) (h₁ : c*M ≤ R*b) :
    c * (u/b) ≤ 4*R^4*K := by
  rw [← mul_div_assoc,div_le_iff₀ hb]
  calc
    _ ≤ c*(2*M*K) := mul_le_mul_of_nonneg_left h hc
    _ = 2*(c*M)*K := by ring
    _ ≤ 2*(R*b)*K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ zero_le_two) hk
    _ = (2*R)*K*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) (le_self_pow₀ hr (by decide)) (zero_le_one.trans hr)
        (by norm_num)) hk) hb.le

private theorem paired {p : ℕ} {u : ℝ} (hp : p ≤ 2)
    (hc : 0 ≤ c) (hM : 0 < M) (hb : 0 < b) (hg : 0 < g)
    (hr : 1 ≤ R) (hk : 0 ≤ K) (hu : 0 ≤ u) (h : w*u ≤ M^p*K)
    (h₁ : c*M ≤ R*b) (h₂ : c^2 ≤ R^2*g*w) :
    c^(p+2) * (4*u/(g*b^p)) ≤ 4*R^4*K := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = 4*c^2*c^p*u := by rw [pow_add];ring
    _ ≤ 4*(R^2*g*w)*c^p*u := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity)) hu
    _ = 4*R^2*g*c^p*(w*u) := by ring
    _ ≤ 4*R^2*g*c^p*(M^p*K) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 4*R^2*g*(c*M)^p*K := by rw [mul_pow];ring
    _ ≤ 4*R^2*g*(R*b)^p*K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)) hk
    _ = 4*R^(2+p)*K*(g*b^p) := by rw [pow_add,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (by norm_num)) hk)
      (by positivity)

variable [Fintype I] [Fintype E] [DecidableEq I] (G : NonGaussian.Bridge.Graph I E)
    (D : Finset α) (P : α → I) {q : I → ℝ} (y v : I)

theorem budget_diagonal (hq : 0 ≤ q) (hM : 0 < M) (hw : 0 ≤ w) :
    diagonal G q D P y v ≤ 2 * M * budget G q D P y v M w := by
  have he : diagonal G q D P y v / 2 / M ≤ budget G q D P y v M w :=
    (le_add_of_nonneg_right (mul_nonneg hw (pairs_nonneg ..))).trans
      (le_add_of_nonneg_right (mul_nonneg hw
        (coupled_nonneg G D P y v hq fun _ _ ht => power_nonneg _ _ hM.le 2 ht)))
  rw [div_le_iff₀' hM,div_le_iff₀' zero_lt_two,← mul_assoc] at he
  exact he

theorem budget_pair (hq : 0 ≤ q) (hM : 0 < M) (hw : 0 ≤ w) :
    w * pairs G q D P y v ≤ budget G q D P y v M w :=
  (le_add_of_nonneg_left (div_nonneg (div_nonneg (diagonal_nonneg ..) zero_le_two) hM.le)).trans
    (le_add_of_nonneg_right (mul_nonneg hw
      (coupled_nonneg G D P y v hq fun _ _ ht => power_nonneg _ _ hM.le 2 ht)))

theorem budget_first (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M) (hw : 0 ≤ w) :
    w * coupled G q D P y v (clock q D P) ≤ M * budget G q D P y v M w := by
  have h := coupled_mono G D P y v hq (continuous_clock q D P)
    ((continuous_const (y := M)).mul ((continuous_const (y := (1:ℝ))).add (continuous_power q D P M 2)))
    (fun r _ _ => (div_le_iff₀' hM).mp (by
      change clock q D P r/M ≤ 1 + (clock q D P r/M)^2
      nlinarith only [sq_nonneg (clock q D P r/M-1/2)]))
  change _ ≤ coupled G q D P y v (fun r => M * (1 + timePower q D P M 2 r)) at h
  rw [coupled_scale,coupled_add G _ _ _ _ hq continuous_const (continuous_power ..),
    coupled_one G q D P y v hq hu] at h
  refine (mul_le_mul_of_nonneg_left h hw).trans ?_
  unfold budget base
  linarith only [mul_nonneg hM.le (div_nonneg
    (div_nonneg (diagonal_nonneg G q D P y v) zero_le_two) hM.le)]

theorem budget_square (hM : 0 < M) (hw : 0 ≤ w) :
    w * coupled G q D P y v (fun r => (clock q D P r)^2) ≤ M^2 * budget G q D P y v M w := by
  have he : (fun r => (clock q D P r)^2) = fun r => M^2 * timePower q D P M 2 r := by
    funext r
    rw [timePower,div_pow,mul_div_cancel₀ _ (by positivity)]
  rw [he,coupled_scale,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (base_nonneg hM.le hw)) (sq_nonneg _)

theorem normalized (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M) (hw : 0 ≤ w)
    (hb : 0 < b) (hg : 0 < g) (hr : 1 ≤ R) (hc : 0 ≤ c)
    (h₁ : c*M ≤ R*b) (h₂ : c^2 ≤ R^2*g*w) (k : ℕ) (h : k ≤ 4) :
    c^k * total D P k (payment G q y v b g) ≤
      4*R^4*budget G q D P y v M w := by
  have hk := budget_nonneg (G := G) (D := D) (P := P) (y := y) (v := v) hq hM.le hw
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [total_zero,payment,mul_zero]
    positivity
  · rw [total_one,pow_one]
    exact ordinary hc hb hr hk (budget_diagonal G D P y v hq hM hw) h₁
  · refine le_trans (mul_le_mul_of_nonneg_left (total_two D P G y v b hq hu hg)
      (pow_nonneg hc _)) ?_
    have hp := pairs_nonneg G q D P y v
    have he := paired (p := 0) (by decide) hc hM hb hg hr hk hp
      (by rw [pow_zero,one_mul]; exact budget_pair G D P y v hq hM hw) h₁ h₂
    rw [pow_zero,mul_one] at he
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hp)
        hg.le) (pow_nonneg hc _)).trans he
  · refine le_trans (mul_le_mul_of_nonneg_left (total_three D P G y v hq hu hb hg)
      (pow_nonneg hc _)) ?_
    have hp := coupled_nonneg G D P y v hq (fun _ _ ht => clock_nonneg D P ht)
    have he := paired (p := 1) (by decide) hc hM hb hg hr hk hp
      (by rw [pow_one]; exact budget_first G D P y v hq hu hM hw) h₁ h₂
    rw [pow_one] at he
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 4)) (by positivity))
      (pow_nonneg hc _)).trans he
  refine le_trans (mul_le_mul_of_nonneg_left (total_four D P G y v hq hu hb hg)
    (pow_nonneg hc _)) ?_
  exact paired (p := 2) le_rfl hc hM hb hg hr hk
    (coupled_nonneg G D P y v hq fun _ _ _ => sq_nonneg _) (budget_square G D P y v hM hw) h₁ h₂

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

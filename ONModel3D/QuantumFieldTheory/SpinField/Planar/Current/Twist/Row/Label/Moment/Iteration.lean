module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Prune
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Iterate the subdivision with fourth-power decay. Three powers
are spent on the number of children. The fourth absorbs the penalty.
At the terminal scale use the first ordinary time and the zeroth
two-chain mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian NonGaussian.Bridge Chain Finset
open NonGaussian.Encounter (cube cube_card)
open NonGaussian.Relative (cell penalty)

variable {I E : Type} {q r : I → ℝ} {D B : Finset Site} {P : Site → I}
    {L t m K : ℕ} {A M w R C : ℝ}

def side (L t i : ℕ) := L^i*(2*t)

def ratio (L K i : ℕ) := (L:ℝ)^(K-i)

theorem side_succ (L t i : ℕ) : side L t (i+1) = L*(2*(L^i*t)) := by
  rw [side,pow_succ]
  ring

theorem fortify (hL : 1 ≤ L) (hb : 2*penalty m ≤ L) (ha : 0 ≤ A)
    (f : (Fin 3 → Fin L) → ℝ) (h : ∀ i, (R*L)^4 * f i ≤ 2*A) :
    R^4 * (penalty m * ∑ i, f i) ≤ A := by
  have hn : 0 < (L:ℝ) := by exact_mod_cast hL
  have hs : (R*L)^4 * (∑ i, f i) ≤ (L:ℝ)^3*(2*A) := by
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq ?_
    rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ (pow_pos hn 4)
  calc
    _ = penalty m * ((R*L)^4 * ∑ i, f i) := by ring
    _ ≤ penalty m * ((L:ℝ)^3*(2*A)) :=
      mul_le_mul_of_nonneg_left hs (by unfold penalty; positivity)
    _ = (2*penalty m) * ((L:ℝ)^3*A) := by ring
    _ ≤ L*((L:ℝ)^3*A) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem cap_clock (hr : 0 ≤ r) (hu : q ≤ 1) (D : Finset Site) (P : Site → I) :
    clock q D P r ≤ D.card := by
  refine (sum_le_card_nsmul _ _ (1:ℝ) fun i _ =>
    (sub_le_self _ (hr (P i))).trans (hu _)).trans_eq ?_
  rw [nsmul_eq_mul,mul_one]

theorem cap_moment (hr : 0 ≤ r) (ht : r ≤ q) (hu : q ≤ 1)
    (hc : (B.card:ℝ) ≤ A) (D : Finset Site) (P : Site → I) (m : ℕ) :
    moment q D B P m r ≤ A^m := by
  have he : ((B∩D).card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card (inter_subset_left ..))
  exact pow_le_pow_left₀ (clock_nonneg _ _ ht) ((cap_clock hr hu _ _).trans (he.trans hc)) _

theorem cap_first (hr : 0 ≤ r) (ht : r ≤ q) (hu : q ≤ 1)
    (ha : 1 ≤ A) (hc : (B.card:ℝ) ≤ A) (D : Finset Site) (P : Site → I) (hm : 0 < m) :
    moment q D B P m r ≤ A^m * clock q D P r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh : clock q (B∩D) P r ≤ clock q D P r :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right ..)
      (fun _ _ _ => sub_nonneg.mpr (ht _))
  rw [moment,pow_succ]
  exact mul_le_mul ((cap_moment hr ht hu hc D P n).trans (pow_le_pow_right₀ ha
    (Nat.le_succ _))) hh (clock_nonneg _ _ ht) (pow_nonneg (zero_le_one.trans ha) _)

variable [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (D : Finset Site) (P : Site → I) (y v : I)

theorem terminal (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 1 ≤ M) (hw : 0 ≤ w)
    (ha : 1 ≤ A) (hc : (B.card:ℝ) ≤ A) (hm : 0 < m) :
    power D B P G y v q m w ≤ A^m * M * budget G q D P y v M w := by
  have ha' := zero_le_one.trans ha
  have hs := see_mono G hq y v (moment_continuous q D B P m)
    ((continuous_const (y := A^m)).mul (continuous_clock q D P))
    (fun _ hr ht => cap_first hr ht hu ha hc D P hm)
  change _ ≤ see G q y v (fun r => A^m * clock q D P r) at hs
  rw [see_mul,first_moment G q D P y v hq] at hs
  have hp := coupled_mono G D P y v hq (moment_continuous q D B P m)
    (continuous_const (y := A^m))
    (fun _ hr ht => cap_moment hr ht hu hc D P m)
  have he : (fun _ : I → ℝ => A^m) = fun _ => A^m * 1 := by simp
  rw [he,coupled_scale,coupled_one G q D P y v hq hu] at hp
  have hm' := zero_lt_one.trans_le hM
  have hb : base G q D P y v M w ≤ budget G q D P y v M w :=
    le_add_of_nonneg_right (mul_nonneg hw
      (coupled_nonneg G D P y v hq fun _ _ ht => power_nonneg _ _ hm'.le 2 ht))
  refine (add_le_add hs (mul_le_mul_of_nonneg_left hp hw)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A^m*M))
  rw [base,mul_assoc (A^m) M,mul_add M,mul_div_cancel₀ _ hm'.ne',mul_add]
  exact add_le_add le_rfl (by
    rw [mul_left_comm w]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (mul_nonneg hw (pairs_nonneg ..)) hM) (by positivity))

set_option maxHeartbeats 420000 in
theorem iterate (hq : 0 ≤ q) (hw : 0 ≤ w) (hL : 1 ≤ L) (ht : 1 ≤ t) (hm : 0 < m)
    (ha : 0 ≤ A) (hb : 2*penalty m ≤ L)
    (h₀ : ∀ o, (ratio L K 0)^4 * power D (cube o (side L t 0)) P G y v q m w ≤ A)
    (h : ∀ i < K, ∀ o, (ratio L K (i+1))^4 *
      (4^m * charges D (cube o (side L t (i+1))) P G y v q o m (L^i*t) w) ≤ A)
    (o : Site) : power D (cube o (side L t K)) P G y v q m w ≤ 2*A := by
  suffices ∀ i ≤ K, ∀ x, (ratio L K i)^4 *
      power D (cube x (side L t i)) P G y v q m w ≤ 2*A by
    simpa only [ratio,Nat.sub_self,pow_zero,one_pow,one_mul] using this K le_rfl o
  intro i
  induction i with
  | zero => exact fun _ x => (h₀ x).trans (by linarith only [ha])
  | succ i ih =>
    intro hi x
    have hL' : 0 < L := hL
    have ht' : 0 < t := ht
    have hl : 1 ≤ L^i*t := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have he : side L t i = 2*(L^i*t) := by unfold side; ring
    have hr : ratio L K i = ratio L K (i+1)*L := by
      rw [ratio,ratio,show K-i = K-(i+1)+1 by omega,pow_succ]
    rw [side_succ]
    refine (mul_le_mul_of_nonneg_left (step D P G y v x hq hw hL hl hm)
      (by positivity : 0 ≤ (ratio L K (i+1))^4)).trans ?_
    rw [mul_add,two_mul A]
    have hh := h i hi x
    rw [side_succ] at hh
    refine add_le_add ?_ hh
    refine fortify hL hb ha (fun j =>
      power D (cell x (2*(L^i*t)) j) P G y v q m w) ?_
    intro j
    have htj := ih (by omega) (NonGaussian.Encounter.child x (2*(L^i*t)) j)
    rw [hr,he] at htj
    exact htj

theorem bottom (hq : 0 ≤ q) (hu : q ≤ 1) (hw : 0 ≤ w) (ht : 1 ≤ t) (hm : 0 < m)
    (hM : 1 ≤ M) (h : (ratio L K 0)^4 * (((2:ℝ)*t)^3)^m ≤ C*M^(m-1))
    (o : Site) :
    (ratio L K 0)^4 * power D (cube o (side L t 0)) P G y v q m w ≤
      C*M^m*budget G q D P y v M w := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he : ((cube o (side L t 0)).card:ℝ) ≤ ((2:ℝ)*t)^3 := by
    simp only [cube_card,side,pow_zero,one_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,le_refl]
  have hh := terminal G D P y v hq hu hM hw
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) ht')) he hm
  have hk := budget_nonneg (G := G) (D := D) (P := P) (y := y) (v := v) hq
    (zero_le_one.trans hM) hw
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (ratio L K 0)^4)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (zero_le_one.trans hM)) hk).trans_eq ?_
  rw [mul_assoc C,← pow_succ, Nat.sub_add_cancel hm]

theorem expense_div (q : I → ℝ) (B : Finset Site) (M w : ℝ) (m : ℕ) :
    expense G q D P y v w (timePower q (B∩D) P M m) =
      power D B P G y v q m w / M^m := by
  have h : timePower q (B∩D) P M m = fun r => (M^m)⁻¹ * moment q D B P m r := by
    funext r
    rw [timePower,div_pow,div_eq_inv_mul,moment]
  rw [h,power,expense,expense,see_mul,coupled_scale,div_eq_inv_mul]
  ring

theorem grid (hq : 0 ≤ q) (hu : q ≤ 1) (hw : 0 ≤ w) (hL : 1 ≤ L) (ht : 1 ≤ t)
    (hm : 0 < m) (hM : 1 ≤ M) (hc : 0 ≤ C) (hb : 2*penalty m ≤ L)
    (h₀ : (ratio L K 0)^4 * (((2:ℝ)*t)^3)^m ≤ C*M^(m-1))
    (h : ∀ i < K, ∀ o, (ratio L K (i+1))^4 *
      (4^m * charges D (cube o (side L t (i+1))) P G y v q o m (L^i*t) w) ≤
          C*M^m*budget G q D P y v M w)
    (o : Site) (hd : D ⊆ cube o (side L t K)) :
    expense G q D P y v w (timePower q D P M m) ≤ 2*C*budget G q D P y v M w := by
  have hM' := zero_lt_one.trans_le hM
  have hp := budget_nonneg (G := G) (D := D) (P := P) (y := y) (v := v) hq hM'.le hw
  have hs := iterate G D P y v hq hw hL ht hm (by positivity) hb
    (bottom G D P y v hq hu hw ht hm hM h₀) h o
  have he := expense_div G D P y v q (cube o (side L t K)) M w m
  rw [inter_eq_right.mpr hd] at he
  rw [he,div_le_iff₀ (pow_pos hM' _)]
  exact hs.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

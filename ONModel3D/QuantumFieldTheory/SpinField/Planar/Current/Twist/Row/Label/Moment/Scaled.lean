module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the independent-position bounds. The extra positive site is
summed under its uniform law only in the part with no close-pair
tariff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian.Bridge Chain Finset

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ}
    {D B : Finset Site} {P : Site → I} {m l : ℕ} {t : Site} {b g C A c M w K R : ℝ}
    (s : Screen G q D B P m l t b g C A c) (y v : I)

def allowance (m : ℕ) (K : ℝ) := ((m+m+1).factorial:ℝ) * (5*K)

theorem Screen.rows (hb : 0 < b) (hg : 0 < g) (hk : 0 ≤ K)
    (h : Cheap (fun i : ↥D => P i) (payment G q y v b g) c K) :
    (∑ x, s.row y v x []) ≤ allowance m K := by
  simp only [Screen.row,envelope,List.append_nil]
  refine (pair_sum _ m s.main s.aux (payment_nonneg G q y v hb.le hg.le) hk h).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _)))
    (by positivity)

theorem Screen.tail (hd : D.Nonempty) (hc : (D.card:ℝ)⁻¹ ≤ c)
    (hb : 0 < b) (hg : 0 < g) (hk : 0 ≤ K)
    (h : Cheap (fun i : ↥D => P i) (payment G q y v b g) c K) :
    (∑ d : ↥D, ∑ x, s.row y v x [P d]) ≤ D.card * allowance m K := by
  have hn : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr hd
  have ht : Sparse (fun _ : ↥D => (D.card:ℝ)⁻¹) c := by
    refine ⟨fun _ => by positivity,?_,fun _ => hc⟩
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  rw [← inv_mul_le_iff₀ hn,mul_sum]
  exact triple_sum _ m s.main s.aux ht (payment_nonneg G q y v hb.le hg.le) hk h

include s in
theorem Screen.distributed (hq : 0 ≤ q) (hu : q ≤ 1) (hd : D.Nonempty)
    (hw : 0 ≤ w) (hc : (D.card:ℝ)⁻¹ ≤ c)
    (hb : 0 < b) (hg : 0 < g) (hk : 0 ≤ K) (hm : Odd m)
    (h : Cheap (fun i : ↥D => P i) (payment G q y v b g) c K) :
    charges D B P G y v q t m l w ≤
      2 * factor m b C A * allowance m K * (1 + w*g*(D.card:ℝ)^2*(C+1)) := by
  have h₁ := s.rows y v hb hg hk h
  have h₂ := s.tail y v hd hc hb hg hk h
  have ht : 0 ≤ ∑ i, ∑ j, s.tariff i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => s.nn _ _
  have hx : 0 ≤ ∑ x, s.row y v x [] := sum_nonneg fun _ _ => s.row_nonneg _ _ hb hg _ _
  have hp := factor_nonneg m C hb.le s.mono
  have hh := add_le_add (mul_le_mul s.mean h₁ hx (ht.trans s.mean))
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg D.card))
  have he := s.bridge_all y v hq hu hb hg hm
  have hf := s.attached_all y v hq hu hb hg hm
  refine (add_le_add (he.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hh (by positivity))) hw)).trans_eq ?_
  ring

def loss (m : ℕ) (b g C A w n R : ℝ) :=
  2 * factor m b C A * allowance m (4*R^4) * (1+w*g*n^2*(C+1))

include s in
theorem Screen.scaled (hq : 0 ≤ q) (hu : q ≤ 1) (hd : D.Nonempty)
    (hM : 0 < M) (hw : 0 ≤ w) (hc : (D.card:ℝ)⁻¹ ≤ c)
    (hb : 0 < b) (hg : 0 < g) (hr : 1 ≤ R)
    (h₁ : c*M ≤ R*b) (h₂ : c^2 ≤ R^2*g*w) (hm : Odd m) :
    charges D B P G y v q t m l w ≤
      loss m b g C A w D.card R * budget G q D P y v M w := by
  have hn : 0 ≤ c := le_trans (by positivity) hc
  have hp := budget_nonneg (G := G) (D := D) (P := P) (y := y) (v := v) hq hM.le hw
  refine (s.distributed y v hq hu hd hw hc hb hg (by positivity :
      0 ≤ 4*R^4*budget G q D P y v M w) hm
    (normalized G D P y v hq hu hM hw hb hg hr hn h₁ h₂)).trans_eq ?_
  unfold loss allowance
  ring

open NonGaussian.Encounter (cube)
open NonGaussian.Relative (penalty)

/-- The scale test uses scalar inequalities, an interior word, and
interior responses. It is independent of the endpoints y and v. -/
def Admissible (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (D B : Finset Site) (P : Site → I) (m l : ℕ) (t : Site) (M w Δ K : ℝ) : Prop :=
  ∃ b g C A c R : ℝ, 0 < b ∧ 0 < g ∧ 1 ≤ R ∧ (D.card:ℝ)⁻¹ ≤ c ∧
    c*M ≤ R*b ∧ c^2 ≤ R^2*g*w ∧
    Δ^4 * (4^m * loss m b g C A w D.card R) ≤ K*M^m ∧
    Nonempty (Screen G q D B P m l t b g C A c)

variable {Δ : ℝ}

theorem Admissible.bound (h : Admissible G q D B P m l t M w Δ K)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hd : D.Nonempty)
    (hM : 0 < M) (hw : 0 ≤ w) (hm : Odd m) :
    Δ^4 * (4^m * charges D B P G y v q t m l w) ≤ K*M^m*budget G q D P y v M w := by
  obtain ⟨b,g,C,A,c,R,hb,hg,hr,hc,h₁,h₂,hcost,⟨s⟩⟩ := h
  have hs := s.scaled y v hq hu hd hM hw hc hb hg hr h₁ h₂ hm
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (4:ℝ)^m)) (by positivity : 0 ≤ Δ^4)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  rw [mul_assoc (Δ^4) ((4:ℝ)^m) (loss m b g C A w D.card R)]
  exact mul_le_mul_of_nonneg_right hcost (budget_nonneg hq hM.le hw)

theorem second_of_screens {L a n : ℕ} {o : Site}
    (hq : 0 ≤ q) (hu : q ≤ 1) (hd : D.Nonempty) (hb : 0 < b) (hg : 0 < g)
    (hM : 1 ≤ D.card*b) (hL : 1 ≤ L) (ha : 1 ≤ a) (hm : 3 ≤ m) (ho : Odd m)
    (hk : 1 ≤ K) (hl : 2*penalty m ≤ L) (hs : D ⊆ cube o (side L a n))
    (h₀ : (ratio L n 0)^4 * (((2:ℝ)*a)^3)^m ≤ K*(D.card*b)^(m-1))
    (h : ∀ i < n, ∀ u, Admissible G q D (cube u (side L a (i+1))) P m (L^i*a) u
      (D.card*b) ((D.card:ℝ)^2*g)⁻¹ (ratio L n (i+1)) K) :
    second G q D P y v ≤ price (2*K) * D.card * b *
      (diagonal G q D P y v + b / (D.card * g) * pairs G q D P y v) := by
  have hw : 0 ≤ ((D.card:ℝ)^2*g)⁻¹ := by positivity
  have hk' : 1 ≤ 2*K := one_le_mul_of_one_le_of_one_le (by norm_num) hk
  apply raw hq hu hd hb hg hm hk'
  exact grid G D P y v hq hu hw hL ha (by omega : 0 < m) hM (zero_le_one.trans hk)
    hl h₀ (fun i hi u => (h i hi u).bound y v hq hu hd (zero_lt_one.trans_le hM) hw ho) o hs

theorem small_second (hq : 0 ≤ q) (hu : q ≤ 1) (D : Finset Site) (P : Site → I) :
    second G q D P y v ≤ D.card * (diagonal G q D P y v / 2) := by
  have he := see_mono G hq y v ((continuous_clock q D P).pow 2)
    ((continuous_const (y := (D.card:ℝ))).mul (continuous_clock q D P))
    (fun r hr ht => (sq _).le.trans (mul_le_mul_of_nonneg_right (cap_clock hr hu D P)
      (clock_nonneg D P ht)))
  change _ ≤ see G q y v (fun r => D.card * clock q D P r) at he
  rw [see_mul,first_moment G q D P y v hq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

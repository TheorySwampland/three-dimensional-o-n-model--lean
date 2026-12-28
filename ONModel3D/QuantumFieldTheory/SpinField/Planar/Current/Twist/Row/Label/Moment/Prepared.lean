module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Prune
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average the exchange estimate over the protected auxiliaries. This
calculation is uniform in the signs of the odd word. The distribution
of auxiliaries can be chosen after seeing the marks, and need not be
independent between positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open NonGaussian.Bridge Finset

variable {I E α : Type} [Fintype α] [DecidableEq I] {m : ℕ}

section
variable (P : α → I) (μ ν : α → ℝ) (F : List I → ℝ)
    (x : Fin m → α) (W : List I)

def envelope := ∑ u, mass μ ν x u * hull F (joined P x u ++ W)

variable {P μ ν F x W}

theorem envelope_nonneg (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) (hF : ∀ Z, 0 ≤ F Z)
    (P : α → I) (x : Fin m → α) (W : List I) :
    0 ≤ envelope P μ ν F x W :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nonneg hμ hν _ _) (hull_nonneg hF _)

theorem envelope_sum (P : α → I) (μ ν : α → ℝ) (F : List I → ℝ)
    (x : Fin m → α) (W : List I) (H : ℝ) :
    (∑ u, mass μ ν x u * (H * hull F (joined P x u) + hull F (joined P x u ++ W))) =
      H * envelope P μ ν F x [] + envelope P μ ν F x W := by
  simp only [envelope,List.append_nil,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_left_comm ..)

end

variable [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (P : α → I) (μ ν : α → ℝ)
    (b g H C A : ℝ) (x : Fin m → α) (W N : List I)

/-- A realization with a sparse array of protected dipoles. No weak
site appears in these hypotheses. -/
def Prepared : Prop :=
  ∀ X Y, (List.ofFn (P ∘ x)).Perm (X++Y) → X.length = Y.length+1 →
    ∃ π : (Fin m → α) → ℝ, (∀ u, 0 ≤ π u) ∧ (∑ u, π u) = 1 ∧
      (∀ u, π u ≤ A^m * mass μ ν x u) ∧
      ∀ u, 0 < π u → ∃ U, Stock (joined P x u) (X++U) ∧ Estimate G q b g H C X Y U W N

def factor (m : ℕ) (b C A : ℝ) := constant m C * b^m * A^m

variable {G q P μ ν b g H C A x W N} {X Y : List I} (y v : I)

theorem factor_nonneg (m : ℕ) (C : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ A) :
    0 ≤ factor m b C A :=
  mul_nonneg (mul_nonneg (constant_nonneg ..) (pow_nonneg hb _)) (pow_nonneg ha _)

theorem Prepared.bound (h : Prepared G q P μ ν b g H C A x W N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hh : 0 ≤ H) (hw : W.length ≤ 1)
    (hx : (List.ofFn (P ∘ x)).Perm (X++Y)) (he : X.length = Y.length+1) :
    bill G q y v X Y W N ≤ factor m b C A * g^W.length *
      (H * envelope P μ ν (payment G q y v b g) x [] +
        envelope P μ ν (payment G q y v b g) x W) := by
  obtain ⟨π,hπ,ht,hc,hs⟩ := h X Y hx he
  let F := payment G q y v b g
  let Z (u) := H * hull F (joined P x u) + hull F (joined P x u ++ W)
  have hm : m = X.length+Y.length := by
    simpa only [List.length_ofFn,List.length_append] using hx.length_eq
  have hf (T) : 0 ≤ F T := payment_nonneg G q y v hb.le hg.le _
  have hz (u) : 0 ≤ Z u := add_nonneg (mul_nonneg hh (hull_nonneg hf _)) (hull_nonneg hf _)
  have hd := constant_nonneg m C
  have hp (u) : π u * bill G q y v X Y W N ≤
      factor m b C A * g^W.length * (mass μ ν x u * Z u) := by
    have hr : π u * bill G q y v X Y W N ≤
        π u * (constant m C * (b^m*g^W.length) * Z u) := by
      rcases (hπ u).eq_or_lt with hu'|hu'
      · rw [← hu',zero_mul,zero_mul]
      obtain ⟨U,hU,he'⟩ := hs u hu'
      have hi := he'.bill_le y v hq hu hb hg hw hU
      rw [← hm] at hi
      exact mul_le_mul_of_nonneg_left hi (hπ u)
    apply hr.trans
    refine (mul_le_mul_of_nonneg_right (hc u) (mul_nonneg
      (mul_nonneg hd (by positivity : 0 ≤ b^m*g^W.length)) (hz u))).trans_eq ?_
    unfold factor
    ring
  have hu' := sum_le_sum (s := univ) (fun u _ => hp u)
  rw [← sum_mul,ht,one_mul,← mul_sum] at hu'
  unfold Z at hu'
  rw [envelope_sum] at hu'
  exact hu'

end

section
open MeasureTheory NonGaussian.Bridge Chain Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (D B : Finset Site) (P : Site → I) (m l : ℕ) (t : Site) (b g C A c : ℝ)

structure Screen where
  marks : ↥D → ℝ
  offsets : ↥D → ℝ
  tariff : ↥D → ↥D → ℝ
  main : Sparse marks c
  aux : Sparse offsets c
  full : ∀ i ∈ D, q (P i) = 1
  mono : 0 ≤ A
  nn : ∀ i j, 0 ≤ tariff i j
  mean : (∑ i, ∑ j, tariff i j) ≤ C * (D.card:ℝ)^2
  single : ∀ x : Fin m → ↥D, valid B l t t (fun i => x i) →
    Prepared G q (fun i : ↥D => P i) marks offsets b g 1 C A x [] []
  extra : ∀ a d : ↥D, ∀ x : Fin m → ↥D, valid B l a d (fun i => x i) →
    Prepared G q (fun i : ↥D => P i) marks offsets b g (tariff a d) C A x [P d] [P a]

variable {G q D B P m l t b g C A c}
    (s : Screen G q D B P m l t b g C A c) (y v : I)

def Screen.row (x : Fin m → ↥D) (W : List I) :=
  envelope (fun i : ↥D => P i) s.marks s.offsets (payment G q y v b g) x W

theorem Screen.row_nonneg (hb : 0 < b) (hg : 0 < g) (x : Fin m → ↥D) (W : List I) :
    0 ≤ s.row y v x W :=
  envelope_nonneg s.main.nonneg s.aux.nonneg (payment_nonneg G q y v hb.le hg.le) _ _ _

include s in
theorem Screen.radius (x : Fin m → ↥D) (z : I) (hz : z ∈ List.ofFn (fun i => P (x i))) :
    q z = 1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact s.full _ (x i).property

theorem Screen.bridge (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hm : Odd m) (x : Fin m → ↥D) :
    see G q y v (sample q D B P l t t x) ≤ factor m b C A * (s.row y v x [] + s.row y v x []) := by
  have hn := s.row_nonneg y v hb hg x []
  have hp := mul_nonneg (factor_nonneg m C hb.le s.mono) (add_nonneg hn hn)
  by_cases hi : valid B l t t (fun i => (x i).val)
  · have hs : sample q D B P l t t x = Moment.marks q (List.ofFn (fun i => P (x i))) := by
      funext r
      exact ite_eq_left hi
    rw [hs]
    refine odd_bridge G y v hq hu (by rwa [List.length_ofFn]) (s.radius x) hp ?_
    intro X Y hxy he
    have h := (s.single x hi).bound y v hq hu hb hg zero_le_one (by simp) hxy he
    simpa only [Screen.row,List.length_nil,pow_zero,mul_one,one_mul] using h
  have hs : sample q D B P l t t x = fun _ => 0 := by funext r; exact ite_eq_right hi
  rw [hs,see_const G hq,mul_zero]
  exact hp

theorem Screen.attached (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hm : Odd m) (a d : ↥D) (x : Fin m → ↥D) (k j : I)
    (h : ∀ X Y, bill G q k j X Y [P d] [P a] = bill G q y v X Y [P d] [P a]) :
    attach G q k j (P a) (P d) (sample q D B P l a d x) ≤
      factor m b C A * g * (s.tariff a d * s.row y v x [] + s.row y v x [P d]) := by
  have hn := s.row_nonneg y v hb hg x
  have hp := mul_nonneg (mul_nonneg (factor_nonneg m C hb.le s.mono) hg.le)
    (add_nonneg (mul_nonneg (s.nn a d) (hn [])) (hn [P d]))
  by_cases hi : valid B l a d (fun i => (x i).val)
  · have hs : sample q D B P l a d x = Moment.marks q (List.ofFn (fun i => P (x i))) := by
      funext r
      exact ite_eq_left hi
    rw [hs]
    refine odd_attach G k j (P a) (P d) hq hu (s.full _ a.property) (s.full _ d.property)
      (by rwa [List.length_ofFn]) (s.radius x) hp ?_
    intro X Y hxy he
    rw [h X Y]
    have hi' := (s.extra a d x hi).bound y v hq hu hb hg (s.nn a d) (by simp) hxy he
    simpa only [Screen.row,List.length_cons,List.length_nil,Nat.zero_add,pow_one] using hi'
  have hs : sample q D B P l a d x = fun _ => 0 := by funext r;exact ite_eq_right hi
  rw [hs,attach]
  simp only [zero_mul,see,integral_zero]
  exact hp

theorem Screen.bridge_all (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hm : Odd m) :
    chargeBridge D B P G y v q t m l ≤ 2 * factor m b C A * ∑ x, s.row y v x [] := by
  refine (sum_le_sum (s := univ) (fun x _ => s.bridge y v hq hu hb hg hm x)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib]
  ring

theorem Screen.attached_all (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hm : Odd m) :
    chargeBoth D B P G y v q m l ≤
      2 * factor m b C A * g * ((∑ i, ∑ j, s.tariff i j) * (∑ x, s.row y v x []) +
        D.card * ∑ d : ↥D, ∑ x, s.row y v x [P d]) := by
  let R (a d : ↥D) := s.tariff a d * (∑ x, s.row y v x []) + ∑ x, s.row y v x [P d]
  have hh (a d : ↥D) :
      chargeOne D B P G y v q a d m l + chargeOne D B P G v y q a d m l ≤
      2 * factor m b C A * g * R a d := by
    have hu₁ := sum_le_sum (s := univ) fun x _ =>
      s.attached y v hq hu hb hg hm a d x y v (fun _ _ => rfl)
    have hu₂ := sum_le_sum (s := univ) fun x _ =>
      s.attached y v hq hu hb hg hm a d x v y (fun X Y => bill_comm G q v y X Y _ _)
    refine (add_le_add hu₁ hu₂).trans_eq ?_
    simp only [R,← mul_sum,sum_add_distrib]
    ring
  rw [chargeBoth,← sum_coe_sort D]
  refine le_trans (b := ∑ i : ↥D, ∑ j : ↥D, 2 * factor m b C A * g * R i j) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_coe_sort D]
    exact sum_le_sum fun j _ => hh i j
  simp only [← mul_sum,R,sum_add_distrib,← sum_mul,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,le_refl]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

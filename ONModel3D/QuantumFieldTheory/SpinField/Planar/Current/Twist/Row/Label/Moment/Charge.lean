module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Retain

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the two-weak word by ordinary and three-site costs and an
unweighted separated word. The term involving the extra pair is
charged only when its positive end is absent from the retained labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian.Bridge Sector Arm
open Occupation (unit charge_unit)
open StatisticalMechanics.PhaseDiagram XY XY.Current
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (y v : I)
    (b g H C : ℝ) (X Y U W N : List I)

def issue (i j : I) := fourier G.charge (G.weaken q) (source X Y W N i j) *
  (Real.sqrt (q y) * Real.sqrt (q v) * fourier G.charge (G.weaken q) (receiver X U y v i j))

omit [DecidableEq I] in
theorem issue_exchange :
    bill G q y v X Y W N * fourier G.charge (G.weaken q) (labels X / labels U) ≤
      both (X++U++W) (issue G q y v X Y U W N) := by
  rw [bill,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (exchange G q X Y U W N y v)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  rw [both_mul]
  exact congrArg (both _) (funext fun _ => funext fun _ => mul_left_comm ..)

/-- Inputs on ordinary interior labels only. -/
structure Estimate : Prop where
  pos : 0 ≤ C
  pair : 0 ≤ H
  full : ∀ x ∈ X++U++W, q x = 1
  count : U.length = X.length
  lower : g^X.length ≤ C * fourier G.charge (G.weaken q) (labels X / labels U)
  single : ∀ x ∈ X++W, ∀ a ∈ U, response G q x a ≤ g
  double : ∀ x ∈ X, ∀ a d, Stock U [a,d] → four G x x a d q ≤ g*b
  separated : ∀ {i j}, (s : Selection X U W i j) →
    fourier G.charge (G.weaken q)
      (leftWord s.plain Y (s.marked++s.extra) (s.retired++N)) ≤
        C * b^(s.plain.length+Y.length) * g^(1+s.extra.length) *
          (if s.added = [] then H else 1)

variable {q b g H C X Y U W N} {i j : I} {V : List I}

omit [Fintype E] in
theorem bundle_unit (L : List I) (h : ∀ x ∈ L, q x = 1) :
    ratePower (Real.sqrt ∘ q) (bundle L) = 1 := by
  induction L with
  | nil => simp [bundle,ratePower]
  | cons x L ih =>
    rw [bundle,ratePower_add,unit,ratePower_single,Function.comp_apply,h x List.mem_cons_self,
      Real.sqrt_one,one_mul]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem weak_receiver (s : Selection X U W i j) (h : ∀ x ∈ X++U++W, q x = 1) :
    Real.sqrt (q y) * Real.sqrt (q v) *
      fourier G.charge (G.weaken q) (receiver X U y v i j) =
    weak G q y v (group s.marked (s.plain++s.added)) s.aux := by
  have hx (x) (hx : x ∈ s.marked++s.plain) :=
    h x (List.mem_append_left _ (List.mem_append_left _ (s.original.mem_iff.mpr hx)))
  have hp : ∀ x ∈ group s.marked (s.plain++s.added), q x = 1 := by
    intro x he
    simp only [group,List.mem_append,or_self] at he
    rcases he with he | he | he
    · exact hx x (List.mem_append_left _ he)
    · exact hx x (List.mem_append_right _ he)
    exact h x (List.mem_append_right _ (s.external.mem_iff.mpr (List.mem_append_left _ he)))
  have hn : ∀ x ∈ s.aux, q x = 1 := fun x he => h x
    (List.mem_append_left _ (List.mem_append_right _ (s.auxiliary.mem_iff.mpr
      (List.mem_append_right _ he))))
  rw [s.receiver_eq,weak,residual_eq,ratePower_add,ratePower_add,bundle_unit _ hp,bundle_unit _ hn]
  simp only [one_mul,monomial_mul,bundle_charge,charge_unit]
  simp only [unit,ratePower_single,
    Function.comp_apply,mul_comm (Real.sqrt (q y)),mul_comm (evaluation y),mul_assoc,group]

variable {G}

theorem Estimate.issue_le (h : Estimate G q b g H C X Y U W N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (sv : Stock V (X++U)) (s : Selection X U W i j) :
    issue G q y v X Y U W N i j ≤
      C * multiplicity X.length * (b^(X.length+Y.length)*g^(X.length+W.length)) *
      (H * hull (payment G q y v b g) V + hull (payment G q y v b g) (V++W)) := by
  obtain ⟨L,hs,hl,hp⟩ := s.paid G y v Y h.count hq hu hb hg h.single h.double
  let F := payment G q y v b g
  let Z := weak G q y v (group s.marked (s.plain++s.added)) s.aux
  let u := b^(s.plain.length+Y.length)
  let w := g^(1+s.extra.length)
  let K := b^(X.length+Y.length)*g^(X.length+W.length)
  let J := if s.added = [] then H else 1
  have hf : ∀ L, 0 ≤ F L := payment_nonneg G q y v hb.le hg.le
  have hJ : 0 ≤ J := by
    unfold J
    split
    · exact h.pair
    exact zero_le_one
  have hh : J * F L ≤ H * hull F V + hull F (V++W) := by
    by_cases he : s.added = []
    · rw [he,List.append_nil] at hs
      rw [show J = H from ite_eq_left he]
      exact (mul_le_mul_of_nonneg_left (hull_ge hf (sv.trans hs) hl) h.pair).trans
        (le_add_of_nonneg_right (hull_nonneg hf _))
    rw [show J = 1 from ite_eq_right he,one_mul]
    have hx := (sv.append ((Stock.left _ _).perm s.external)).trans hs
    exact (hull_ge hf hx hl).trans (le_add_of_nonneg_left (mul_nonneg h.pair (hull_nonneg hf _)))
  rw [issue,s.source_eq,weak_receiver G y v s h.full]
  have hm := multiplicity_nonneg X.length
  have hc := h.pos
  calc
    _ ≤ (C*u*w*J) * Z := mul_le_mul_of_nonneg_right (h.separated s) (weak_nonneg ..)
    _ = C * J * (u*w*Z) := by ring
    _ ≤ C * J * (multiplicity X.length * K * F L) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hc hJ)
    _ = C * multiplicity X.length * K * (J * F L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by unfold K; positivity)

def constant (m : ℕ) (C : ℝ) :=
  C^2 * (2*(m:ℝ)+1)^2 * multiplicity m

theorem constant_nonneg (m : ℕ) (C : ℝ) : 0 ≤ constant m C :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (multiplicity_nonneg m)

omit [Fintype I] [DecidableEq I] in
theorem options_le {m : ℕ} (h : X.length ≤ m) (hU : U.length = X.length) (hW : W.length ≤ 1) :
    options (X++U++W) * multiplicity X.length ≤ (2*(m:ℝ)+1)^2 * multiplicity m := by
  have ht : (((X++U++W).length : ℕ) : ℝ) ≤ 2*m+1 := by
    exact_mod_cast (show (X++U++W).length ≤ 2*m+1 by
      simp only [List.length_append]
      omega)
  have hi : (X.length:ℝ) ≤ m := Nat.cast_le.mpr h
  rw [options,sq (2*(m:ℝ)+1)]
  refine mul_le_mul (mul_le_mul ht ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans ht)
    (Nat.cast_nonneg _) (by positivity)) ?_ (multiplicity_nonneg _) (by positivity)
  unfold multiplicity
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left hi _) _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le h)) _)
    (sq_nonneg _) (sq_nonneg _)

theorem Estimate.bill_le (h : Estimate G q b g H C X Y U W N)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 0 < b) (hg : 0 < g)
    (hw : W.length ≤ 1) (sv : Stock V (X++U)) :
    bill G q y v X Y W N ≤
      constant (X.length+Y.length) C * (b^(X.length+Y.length)*g^W.length) *
      (H * hull (payment G q y v b g) V + hull (payment G q y v b g) (V++W)) := by
  let K := b^(X.length+Y.length)*g^W.length
  let R := H * hull (payment G q y v b g) V + hull (payment G q y v b g) (V++W)
  let T := X++U++W
  let m := X.length + Y.length
  have hc := h.pos
  have hr : 0 ≤ R := add_nonneg
    (mul_nonneg h.pair (hull_nonneg (payment_nonneg G q y v hb.le hg.le) _))
    (hull_nonneg (payment_nonneg G q y v hb.le hg.le) _)
  have hk : 0 ≤ K := by unfold K;positivity
  have ht : options T * multiplicity X.length ≤ (2*(m:ℝ)+1)^2 * multiplicity m :=
    options_le (Nat.le_add_right ..) h.count hw
  have he := issue_exchange G q y v X Y U W N
  have hf : both T (issue G q y v X Y U W N) ≤ T.length * (((T.length-1:ℕ):ℝ) *
      (C * multiplicity X.length * (b^m*g^(X.length+W.length)) * R)) :=
    both_bound fun i j _ hT => (select hT).elim fun s => h.issue_le y v hq hu hb hg sv s
  apply le_of_mul_le_mul_right _ (pow_pos hg X.length)
  calc
    _ ≤ bill G q y v X Y W N *
        (C * fourier G.charge (G.weaken q) (labels X / labels U)) :=
      mul_le_mul_of_nonneg_left h.lower (bill_nonneg ..)
    _ = C * (bill G q y v X Y W N *
        fourier G.charge (G.weaken q) (labels X / labels U)) := mul_left_comm ..
    _ ≤ C * (T.length * (((T.length-1:ℕ):ℝ) *
        (C * multiplicity X.length * (b^m*g^(X.length+W.length)) * R))) :=
      mul_le_mul_of_nonneg_left (he.trans hf) hc
    _ = C^2 * (options T * multiplicity X.length) * K * R * g^X.length := by
      simp only [options,K,m,pow_add]
      ring
    _ ≤ C^2 * ((2*(m:ℝ)+1)^2 * multiplicity m) * K * R * g^X.length := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) hk) hr) (pow_nonneg hg.le _)
    _ = _ := by
      change _ = constant m C * K * R * g^X.length
      rw [constant,mul_assoc (C^2) ((2*(m:ℝ)+1)^2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

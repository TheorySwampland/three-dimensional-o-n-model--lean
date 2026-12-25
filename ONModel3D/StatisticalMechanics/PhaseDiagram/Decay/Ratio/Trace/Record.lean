module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Word
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Ellipsoid

/-! The inequality of a record of net charge one, arrival/triple.md (2), from the
two signs (3), with the linear terms removed. Write `Z (a, b)` for the one-sided
integral with the additional exponent `z a + conj z b`. The curvature is the second
derivative of `log Z (P, t D)` at zero, multiplied by `Z (P, 0) ^ 2`. The response is
the second derivative of `∂ q log Z (P, t D)` at zero, multiplied by `Z (P, 0) ^ 3`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Finset
open Duration (Window)

/-- The derivatives `Z`, `Z'`, `Z''` in `t` along `(P, t D)`. -/
def level (A : Table) (P D : Window) : ℕ → ℝ
  | 0 => read A (leg P)
  | 1 => read A (leg P ^ 2 * anti D) / 2
  | _ => read A (leg P ^ 3 * anti D ^ 2) / 6

/-- The derivatives in `t` of the derivative of `Z` in the positive direction `q`. -/
def tilt (A : Table) (P q D : Window) : ℕ → ℝ
  | 0 => read A (leg q)
  | 1 => read A (leg P * anti D * leg q)
  | _ => read A (leg P ^ 2 * anti D ^ 2 * leg q) / 2

/-- A nonzero record of net charge one on the sites `S`. -/
structure IsNet (S : Set Site) (A : Table) : Prop where
  pos : ∀ x ∈ S, 0 < read A (X (x, false))
  curvature : ∀ P D : Window, 0 ≤ P → ↑P.support ⊆ S → ↑D.support ⊆ S →
    level A P D 2 * level A P D 0 ≤ level A P D 1 ^ 2
  response : ∀ P q D : Window, 0 ≤ P → 0 ≤ q → ↑P.support ⊆ S → ↑q.support ⊆ S →
    ↑D.support ⊆ S →
    tilt A P q D 2 * level A P D 0 ^ 2 - 2 * tilt A P q D 1 * level A P D 1 * level A P D 0 -
      tilt A P q D 0 * level A P D 2 * level A P D 0 + 2 * tilt A P q D 0 * level A P D 1 ^ 2 ≤ 0

/-- The algebra of the two signs. -/
theorem signs {m g h l f k : ℝ} (hm : 0 < m) (hl : 0 < l) (h1 : h * m ≤ g ^ 2)
    (h2 : k * m ^ 2 - 2 * f * g * m - l * h * m + 2 * l * g ^ 2 ≤ 0) :
    (g / m - f / l) ^ 2 ≤ f ^ 2 / l ^ 2 - k / l := by
  have h3 : k * m ^ 2 - 2 * f * g * m + l * g ^ 2 ≤ 0 := by nlinarith
  have h4 : (g / m - f / l) ^ 2 - (f ^ 2 / l ^ 2 - k / l) =
      (k * m ^ 2 - 2 * f * g * m + l * g ^ 2) / (l * m ^ 2) := by
    field_simp
    ring
  have h5 : (k * m ^ 2 - 2 * f * g * m + l * g ^ 2) / (l * m ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h3 (by positivity)
  linarith

variable {S : Set Site} {A : Table}

theorem read_leg (A : Table) (w : Window) :
    read A (leg w) = ∑ x ∈ w.support, w x * read A (X (x, false)) := by
  rw [leg, Finsupp.sum, map_sum]
  exact sum_congr rfl fun x _ => read_C_mul _ _ _

theorem IsNet.leg_nonneg (h : IsNet S A) {w : Window} (hw : 0 ≤ w) (hs : ↑w.support ⊆ S) :
    0 ≤ read A (leg w) := by
  rw [read_leg]
  exact sum_nonneg fun x hx => mul_nonneg (hw x) (h.pos x (hs hx)).le

theorem IsNet.leg_pos (h : IsNet S A) {w : Window} (hw : 0 ≤ w) (hs : ↑w.support ⊆ S)
    (h0 : w ≠ 0) : 0 < read A (leg w) := by
  rw [read_leg]
  refine sum_pos (fun x hx => mul_pos ((hw x).lt_of_ne' ?_) (h.pos x (hs hx)))
    (Finsupp.support_nonempty_iff.mpr h0)
  exact Finsupp.mem_support_iff.mp hx

theorem IsNet.leg_mono (h : IsNet S A) {v w : Window} (hvw : v ≤ w) (hv : ↑v.support ⊆ S)
    (hw : ↑w.support ⊆ S) : read A (leg v) ≤ read A (leg w) := by
  have h1 := h.leg_nonneg (w := w - v) (fun x => sub_nonneg.mpr (hvw x)) (by
    classical
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_sub (Finset.mem_coe.mp hx)) with h | h
    exacts [hw h, hv h])
  have h2 : leg w = leg (w - v) + leg v := by rw [← leg_add, sub_add_cancel]
  rw [h2, map_add]
  linarith

/-- The inequality (2). -/
theorem IsNet.bound (h : IsNet S A) {P q D : Window} (hP : 0 ≤ P) (hq : 0 ≤ q) (hP0 : P ≠ 0)
    (hq0 : q ≠ 0) (hPs : ↑P.support ⊆ S) (hqs : ↑q.support ⊆ S) (hDs : ↑D.support ⊆ S) :
    (level A P D 1 / level A P D 0 - tilt A P q D 1 / tilt A P q D 0) ^ 2 ≤
      tilt A P q D 1 ^ 2 / tilt A P q D 0 ^ 2 - tilt A P q D 2 / tilt A P q D 0 :=
  signs (h.leg_pos hP hPs hP0) (h.leg_pos hq hqs hq0) (h.curvature P D hP hPs hDs)
    (h.response P q D hP hq hPs hqs hDs)

/-- The neutral word `H t`. -/
def single (P : Window) (d : ℕ → Window) (v : ℕ → ℝ) (t : ℕ) : Word :=
  leg P * anti (d t) - C (v t)

/-- The neutral word `H t u`, for any constants `S`. -/
def double (P : Window) (d : ℕ → Window) (v : ℕ → ℝ) (Q : ℕ → ℕ → ℝ) (t u : ℕ) : Word :=
  C (1 / 2) * leg P ^ 2 * anti (d t) * anti (d u) - C (v t * v u - Q t u)

/-- The word whose readings are `E t u`. -/
def mixed (P : Window) (d : ℕ → Window) (v : ℕ → ℝ) (Q : ℕ → ℕ → ℝ) (t u : ℕ) : Word :=
  double P d v Q t u - C (v t) * single P d v u - C (v u) * single P d v t

variable {n : ℕ} {d : ℕ → Window} {v a : ℕ → ℝ} {Q : ℕ → ℕ → ℝ} {P q : Window}

theorem pair_read (A : Table) (n : ℕ) (a : ℕ → ℝ) (W : ℕ → Word) :
    pair n a (fun t => read A (W t)) = read A (∑ t ∈ range n, C (a t) * W t) := by
  rw [map_sum]
  exact sum_congr rfl fun t _ => (read_C_mul _ _ _).symm

theorem pair_centred (A : Table) :
    pair n a (fun t => read A (centred P (d t) (v t))) =
      level A P (∑ t ∈ range n, a t • d t) 1 - pair n a v * level A P (∑ t ∈ range n, a t • d t) 0 := by
  have h : ∑ t ∈ range n, C (a t) * centred P (d t) (v t) =
      C (1 / 2) * (leg P ^ 2 * anti (∑ t ∈ range n, a t • d t)) - C (pair n a v) * leg P := by
    rw [anti_sum, pair, map_sum, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rw [centred, C_mul]; ring
  rw [pair_read, h, map_sub, read_C_mul, read_C_mul, level, level]
  ring

theorem pair_single (A : Table) :
    pair n a (fun t => read A (single P d v t * leg q)) =
      tilt A P q (∑ t ∈ range n, a t • d t) 1 -
        pair n a v * tilt A P q (∑ t ∈ range n, a t • d t) 0 := by
  have h : ∑ t ∈ range n, C (a t) * (single P d v t * leg q) =
      leg P * anti (∑ t ∈ range n, a t • d t) * leg q - C (pair n a v) * leg q := by
    rw [anti_sum, pair, map_sum, mul_sum, sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rw [single, C_mul]; ring
  rw [pair_read, h, map_sub, read_C_mul, tilt, tilt]

theorem form_mixed (A : Table) :
    form n (fun t u => read A (mixed P d v Q t u * leg q)) a =
      tilt A P q (∑ t ∈ range n, a t • d t) 2 + (pair n a v ^ 2 + form n Q a) *
        tilt A P q (∑ t ∈ range n, a t • d t) 0 -
        2 * pair n a v * tilt A P q (∑ t ∈ range n, a t • d t) 1 := by
  set D := ∑ t ∈ range n, a t • d t with hD
  have h1 : form n (fun t u => read A (mixed P d v Q t u * leg q)) a =
      read A (∑ t ∈ range n, ∑ u ∈ range n, C (a t * a u) * (mixed P d v Q t u * leg q)) := by
    simp only [form, map_sum, read_C_mul]
  have hx : anti D = ∑ t ∈ range n, C (a t) * anti (d t) := anti_sum _ _ _
  have hw : (C (pair n a v) : Word) = ∑ t ∈ range n, C (a t) * C (v t) := by
    simp only [pair, map_sum, C_mul]
  have hq : (C (form n Q a) : Word) = ∑ t ∈ range n, ∑ u ∈ range n, C (a t * a u * Q t u) := by
    simp only [form, map_sum]
  have h2 : ∑ t ∈ range n, ∑ u ∈ range n, C (a t * a u) * (mixed P d v Q t u * leg q) =
      C (1 / 2) * (leg P ^ 2 * anti D ^ 2 * leg q) + C (pair n a v ^ 2 + form n Q a) * leg q -
        C (2 * pair n a v) * (leg P * anti D * leg q) := by
    have e1 : C (1 / 2) * (leg P ^ 2 * anti D ^ 2 * leg q) = ∑ t ∈ range n, ∑ u ∈ range n,
        C (1 / 2) * leg P ^ 2 * leg q * (C (a t) * anti (d t) * (C (a u) * anti (d u))) := by
      simp_rw [← mul_sum]
      rw [← sum_mul, ← hx]
      ring
    have e2 : C (pair n a v ^ 2 + form n Q a) * leg q = ∑ t ∈ range n, ∑ u ∈ range n,
        (leg q * (C (a t) * C (v t) * (C (a u) * C (v u))) +
          leg q * C (a t * a u * Q t u)) := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [← sum_mul, ← hw, ← hq, C_add, C_pow]
      ring
    have e3 : C (2 * pair n a v) * (leg P * anti D * leg q) = ∑ t ∈ range n, ∑ u ∈ range n,
        (leg P * leg q * (C (a t) * C (v t) * (C (a u) * anti (d u))) +
          leg P * leg q * (C (a t) * anti (d t) * (C (a u) * C (v u)))) := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [← sum_mul, ← sum_mul, ← hw, ← hx, C_mul, show (C 2 : Word) = 2 from map_ofNat C 2]
      ring
    rw [e1, e2, e3, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    simp only [mixed, double, single, C_mul, C_sub]
    ring
  have t1 : tilt A P q D 1 = read A (leg P * anti D * leg q) := rfl
  have t2 : tilt A P q D 2 = read A (leg P ^ 2 * anti D ^ 2 * leg q) / 2 := rfl
  have t0 : tilt A P q D 0 = read A (leg q) := rfl
  rw [h1, h2, map_sub, map_add, read_C_mul, read_C_mul, read_C_mul, t0, t1, t2]
  ring

/-- The record inequality for a real combination `a` of the windows `d`, with any
constants `v` and `Q` in place of the two-point functions and of the defect. -/
theorem IsNet.combination (h : IsNet S A) (hP : 0 ≤ P) (hq : 0 ≤ q) (hP0 : P ≠ 0) (hq0 : q ≠ 0)
    (hPs : ↑P.support ⊆ S) (hqs : ↑q.support ⊆ S) (hds : ∀ t < n, ↑(d t).support ⊆ S)
    (v a : ℕ → ℝ) (Q : ℕ → ℕ → ℝ) :
    (pair n a (fun t => read A (centred P (d t) (v t))) / read A (leg P) -
        pair n a (fun t => read A (single P d v t * leg q)) / read A (leg q)) ^ 2 ≤
      pair n a (fun t => read A (single P d v t * leg q)) ^ 2 / read A (leg q) ^ 2 + form n Q a -
        form n (fun t u => read A (mixed P d v Q t u * leg q)) a / read A (leg q) := by
  classical
  have hD : ↑(∑ t ∈ range n, a t • d t).support ⊆ S := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum (Finset.mem_coe.mp hx))
    exact hds t (mem_range.mp ht) (Finsupp.support_smul hx)
  have hm : 0 < read A (leg P) := h.leg_pos hP hPs hP0
  have hl : 0 < read A (leg q) := h.leg_pos hq hqs hq0
  have hb := h.bound hP hq hP0 hq0 hPs hqs hD
  rw [pair_centred, pair_single, form_mixed]
  set D := ∑ t ∈ range n, a t • d t
  change (level A P D 1 / read A (leg P) - tilt A P q D 1 / read A (leg q)) ^ 2 ≤
    tilt A P q D 1 ^ 2 / read A (leg q) ^ 2 - tilt A P q D 2 / read A (leg q) at hb
  change ((level A P D 1 - pair n a v * read A (leg P)) / read A (leg P) -
    (tilt A P q D 1 - pair n a v * read A (leg q)) / read A (leg q)) ^ 2 ≤
    (tilt A P q D 1 - pair n a v * read A (leg q)) ^ 2 / read A (leg q) ^ 2 + form n Q a -
      (tilt A P q D 2 + (pair n a v ^ 2 + form n Q a) * read A (leg q) -
        2 * pair n a v * tilt A P q D 1) / read A (leg q)
  have e1 : (level A P D 1 - pair n a v * read A (leg P)) / read A (leg P) -
      (tilt A P q D 1 - pair n a v * read A (leg q)) / read A (leg q) =
      level A P D 1 / read A (leg P) - tilt A P q D 1 / read A (leg q) := by
    field_simp
    ring
  have e2 : (tilt A P q D 1 - pair n a v * read A (leg q)) ^ 2 / read A (leg q) ^ 2 + form n Q a -
      (tilt A P q D 2 + (pair n a v ^ 2 + form n Q a) * read A (leg q) -
        2 * pair n a v * tilt A P q D 1) / read A (leg q) =
      tilt A P q D 1 ^ 2 / read A (leg q) ^ 2 - tilt A P q D 2 / read A (leg q) := by
    field_simp
    ring
  rw [e1, e2]
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end

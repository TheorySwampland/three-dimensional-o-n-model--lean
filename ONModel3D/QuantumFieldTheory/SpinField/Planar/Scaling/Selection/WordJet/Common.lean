module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A simultaneous good event from two separate moment bounds. The
positive coefficients at the new point are always clipped under p,
while all original coefficients are clipped under q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

open Finset PowerSeries

variable {t : Change} {k m d : ℕ} {a r δ e : ℝ} {x : t.Ω}

/-- The bound on the likelihood ratio is a consequence of membership
in the good event. -/
theorem ratio (hr : 1 ≤ r) (hδ : δ ≤ 1/16) (hx : x ∈ t.atoms)
    (hA : t.original k m a r x ≤ r) (he : t.error k m a x ≤ δ * t.q x) :
    t.q x / 2 ≤ t.p x ∧ t.p x ≤ 2 * t.q x := by
  have hq := t.hq x hx
  have hb : radius (testNorm k a) m (r^2) (t.Q x) ≤ r/16 := by
    linarith only [(t.joint k m a r x).trans hA]
  have h := (unit_bounds (test_one k a) hr (t.q_unit x hx) hb).2.1
  have hc := (test_constant k a _).trans h
  rw [map_sub, coeff_zero_eq_constantCoeff_apply 1, map_one] at hc
  have h₀ := (t.error_zero k m a x hx).trans
    (he.trans (mul_le_mul_of_nonneg_right hδ hq))
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hq
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hq
  constructor <;> linarith only [hq, h₁, h₂, (abs_le.mp h₀).1, (abs_le.mp h₀).2]

structure Good (t : Change) (k m : ℕ) (a r δ : ℝ) (x : t.Ω) : Prop where
  mem : x ∈ t.atoms
  pos : 0 < t.q x
  raw : t.error k m a x ≤ δ * t.q x
  left : t.original k m a r x ≤ r
  right : t.shifted k x ≤ r

/-- Start with absolute errors of the raw tables. The loss from the
unpredicted mark may be included in the variation term. -/
theorem common [DecidableEq t.Ω] (hr : 1 ≤ r) (hd : 0 < d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (he : t.variation k m a + t.momentP k d / r^d + t.momentQ k m a r d / r^d ≤ δ * (e^4 / 3)) :
    ∃ g ⊆ t.atoms, (∑ x ∈ t.atoms \ g, t.q x ≤ e^4) ∧ (∑ x ∈ t.atoms \ g, t.p x ≤ e^4) ∧
      ∀ x ∈ g, Good t k m a r δ x := by
  let E (x : t.Ω) := t.error k m a x + t.p x * (t.shifted k x / r)^d
  have hr' := zero_lt_one.trans_le hr
  have hv x hx : t.error k m a x ≤ E x :=
    le_add_of_nonneg_right (mul_nonneg (t.hp x hx)
      (pow_nonneg (div_nonneg (zero_le_one.trans (t.shifted_one k x)) hr'.le) _))
  have hc x hx : t.p x ≤ 2*t.q x + (E x + t.q x * (t.original k m a r x / r)^d) :=
    (cover_mass (t.hq x hx) (t.centered hr k m a x hx) hd).trans
      (add_le_add le_rfl (add_le_add ((t.error_zero k m a x hx).trans (hv x hx)) le_rfl))
  have hs : (∑ x ∈ t.atoms, E x) + t.momentQ k m a r d / r^d ≤ δ * (e^4 / 3) := by
    simpa only [E, variation, momentP, sum_add_distrib, div_eq_mul_inv, mul_pow,
      ← mul_assoc, ← sum_mul, inv_pow] using he
  obtain ⟨g, hg, hq, hp, h⟩ := moment_trim hd hr' t.hq
    (fun y _ => zero_le_one.trans (t.original_one k m a r y))
    (fun y hy => (t.error_nonneg _ _ _ y hy).trans (hv y hy)) hc hδ (hδ'.trans (by norm_num)) hs
  refine ⟨g, hg, hq.trans (div_le_self (by positivity) (by norm_num)), hp.trans_eq (by ring), ?_⟩
  intro y hy
  obtain ⟨hqy, hEy, ha⟩ := h y hy
  have hy' := hg hy
  have herr := (hv y hy').trans hEy
  have hratio := (ratio hr hδ' hy' ha herr).1
  refine ⟨hy', hqy, herr, ha, ?_⟩
  have hpy : 0 < t.p y := (half_pos hqy).trans_le hratio
  have hs' : (t.shifted k y / r)^d ≤ 1 := by
    apply le_of_mul_le_mul_left _ hpy
    rw [mul_one]
    refine ((le_add_of_nonneg_left (t.error_nonneg _ _ _ y hy')).trans hEy).trans ?_
    linarith only [hratio, hqy, mul_le_mul_of_nonneg_right hδ' hqy.le]
  by_contra! hgt
  exact (one_lt_pow₀ ((one_lt_div hr').mpr hgt) hd.ne').not_ge hs'

theorem Good.density (h : Good t k m a r δ x) :
    testNorm k a (C (t.p x / t.q x) * t.P x - read m (t.Q x)) ≤ δ := by
  apply le_of_mul_le_mul_left _ h.pos
  have he := h.raw
  rw [error, mul_comm δ] at he
  have h₁ := (le_add_of_nonneg_right (mul_nonneg h.pos.le
    (sum_nonneg fun _ _ => Pair.discrepancy_nonneg _ _ _ _))).trans he
  have hh := test_scale k a (t.q x) (C (t.p x / t.q x) * t.P x - read m (t.Q x))
  rw [abs_of_pos h.pos, mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ h.pos.ne'] at hh
  exact hh.symm.trans_le h₁

/-- Each coefficient-wise quotient is taken in its own marginal. Only
the density slot carries the full p/q on this event. -/
theorem Good.estimate (h : Good t k m a r δ x)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 1 ≤ r) (har : a*r ≤ 1)
    (hδ : (r⁻¹)^(m+1) ≤ δ) (hδ' : δ ≤ 1/16) :
    ∀ i ∈ t.legs.insertNone,
      radius (testNorm k a) m r (t.source x i) ≤ testNorm k a (coeff 0 (t.source x i)) + 1 ∧
      testNorm k a (t.substitute x i - read m (t.source x i)) ≤ 84 * δ * r := by
  intro i hi
  constructor
  · have h₁ := (positive_radius (testNorm k a) hr m (t.source x i)).trans
      ((div_le_one (zero_lt_one.trans_le hr)).mpr ((t.source_size k m a r x i hi).trans h.left))
    have h₂ := sub_add_bound (radius (testNorm k a) m r) (t.source x i) (C (coeff 0 (t.source x i)))
    rw [radius_C, add_comm] at h₂
    exact h₂.trans (add_le_add le_rfl h₁)
  cases i with
  | none =>
    have hd := (apply_nonneg _ _).trans h.density
    exact h.density.trans ((by linarith only [hd] : δ ≤ 84*δ).trans
      (le_mul_of_one_le_right (by positivity) hr))
  | some i =>
    have hi' := some_mem_insertNone.mp hi
    refine (t.pair x i).compare ha hu hr har hδ hδ'
      ((t.original_pair _ _ _ _ _ hi').trans h.left)
      ((t.shifted_pair _ _ hi').trans h.right) ?_
    refine (single_le_sum (f := fun j => (t.pair x j).discrepancy k m a)
      (fun _ _ => Pair.discrepancy_nonneg _ _ _ _) hi').trans ?_
    apply le_of_mul_le_mul_left _ h.pos
    rw [mul_comm _ δ]
    exact (le_add_of_nonneg_left (apply_nonneg _ _)).trans h.raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

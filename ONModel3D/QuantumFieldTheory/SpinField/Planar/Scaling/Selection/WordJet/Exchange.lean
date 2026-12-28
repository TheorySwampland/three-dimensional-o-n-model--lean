module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-base change of word coefficients. The test coefficient has
weight aᵏ, recovered after comparing the good set. Each exceptional tail
uses only subword second moments and single positive-degree moments at
its own base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

open Finset PowerSeries

variable {t : Change} {k m d : ℕ} {a r δ e W B : ℝ}

/-- The joint density is included as a single extra factor, with
constant coefficient one at both original points. -/
structure Second (t : Change) (k : ℕ) (a B : ℝ) : Prop where
  one : 1 ≤ B
  left : Subword t.atoms t.q t.legs.insertNone
    (fun x i => testNorm k a (coeff 0 (t.source x i))) B
  right : Subword t.atoms t.p t.legs.insertNone
    (fun x i => realNorm (coeff 0 (t.target x i))) B

theorem target_tail [DecidableEq t.Ω] (h : t.Second k a B) {g : Finset t.Ω}
    (ha : 0 ≤ a) (hu : a ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ W)
    (hp : ∑ x ∈ t.atoms \ g, t.p x ≤ e^4) (h₀ : t.momentP k (4*k) ≤ W^4) :
    ∑ x ∈ t.atoms \ g, |t.p x * observe k a (∏ i ∈ t.legs.insertNone, t.target x i)| ≤
      e * W * (2*B)^t.legs.insertNone.card := by
  have hb := zero_le_one.trans h.one
  refine le_trans ?_ (fourth_tail (A := t.shifted k)
    (pow_nonneg (mul_nonneg (by norm_num) hb) _) he hw sdiff_subset t.hp hp
    (h.right.padded h.one t.hp) h₀)
  refine sum_le_sum fun x hx => ?_
  have hx' := (mem_sdiff.mp hx).1
  have hpx := t.hp x hx'
  rw [abs_mul, abs_of_nonneg hpx]
  refine mul_le_mul_of_nonneg_left ?_ hpx
  change |a^k * coeff k (∏ i ∈ t.legs.insertNone, t.target x i)| ≤ _
  rw [abs_mul, abs_of_nonneg (pow_nonneg ha k)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha hu)).trans ?_
  rw [← realNorm_eq]
  refine coeff_product (N := realNorm) (by simp) _ _ _ (t.shifted_one k x) (fun _ _ => le_rfl)
    (fun i hi => ?_) (le_refl k)
  exact (positive_sum _ le_rfl k _).trans (t.target_size _ _ _ hi)

theorem observed (t : Change) (k m : ℕ) (a : ℝ) :
    (∑ x ∈ t.atoms, t.p x * observe k a (∏ i ∈ t.legs.insertNone, t.target x i)) -
      (∑ x ∈ t.atoms, t.q x * observe k a (read m (∏ i ∈ t.legs.insertNone, t.source x i))) =
        a^k * (t.actual k - t.translated m k) := by
  rw [actual, translated, mul_sub, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by
      rw [prod_insertNone]
      exact mul_left_comm _ _ _
  · exact sum_congr rfl fun x _ => by
      rw [prod_insertNone]
      exact mul_left_comm _ _ _

/-- Full fixed-degree estimate with no common radius of convergence and
no unrestricted moment of the likelihood ratio. -/
theorem bound (h : t.Second k a B) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hr : 1 ≤ r) (har : a*r ≤ 1) (hδ : (r⁻¹)^(m+1) ≤ δ) (hsmall : δ ≤ 1/16)
    (ht : 84 * δ * r ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ W) (hd : 0 < d)
    (hv : t.variation k m a + t.momentP k d / r^d + t.momentQ k m a r d / r^d ≤ δ * (e^4 / 3))
    (hp : t.momentP k (4*k) ≤ W^4) (hq : t.momentQ k m a r (4*m) ≤ W^4) :
    a^k * |t.actual k - t.translated m k| ≤
      84 * δ * r * (6*B)^(t.legs.card+1) + (m+2 : ℝ) * (e * W * (2*B)^(t.legs.card+1)) := by
  classical
  have hd' := (pow_pos (inv_pos.mpr (zero_lt_one.trans_le hr)) _).trans_le hδ
  obtain ⟨g, hg, hqg, hpg, hgood⟩ := common hr hd hd' hsmall hv
  have hs x hx := (hgood x hx).estimate ha hu hr har hδ hsmall
  have hle : (r⁻¹)^(m+1) ≤ 84 * δ * r :=
    hδ.trans ((by linarith only [hd'] : δ ≤ 84 * δ).trans (le_mul_of_one_le_right
      (by positivity) hr))
  have hb := target_tail h ha hu he hw hpg hp
  have h₁ := transfer (test_one k a).le hr hle ht (observe k a) (observe_bound k a) hg
    t.hq h.one h.left (f := t.source) (t := t.substitute)
    (fun _ _ _ _ => le_rfl) (fun x hx i hi => (hs x hx i hi).1)
    (fun x hx i hi => (hs x hx i hi).2) (fun x hx => t.substitute_prod _ (hgood x hx).pos k a)
    he hw hqg (fun x _ => t.original_one k m a r x)
    (fun x _ i hi => (positive_sum _ (one_le_pow₀ (n := 2) hr) m _).trans
      (t.source_size k m a r x i hi)) hq hb
  rw [observed, abs_mul, abs_of_nonneg (pow_nonneg ha _), card_insertNone] at h₁
  exact h₁.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Change

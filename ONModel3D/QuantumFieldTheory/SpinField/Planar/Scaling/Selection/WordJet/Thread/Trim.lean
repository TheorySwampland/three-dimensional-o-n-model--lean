module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Further trimming a common good history by the two local drifts,
the two separation defects and the lifted unconditioned discrepancies.
No coefficient is integrated in the other law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset PowerSeries
open Meet.Sparse
open scoped Classical

namespace Chain

variable {R : Type*} [CommRing R] (v : Chain R) (N : RingSeminorm R) (n d : ℕ) (B : ℝ)

theorem drift_nonneg : 0 ≤ v.drift N n :=
  sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

def control : ℝ := (B * v.drift N n)^d + v.loss N n

theorem control_nonneg (hb : 0 ≤ B) : 0 ≤ v.control N n d B :=
  add_nonneg (pow_nonneg (mul_nonneg hb (v.drift_nonneg _ _)) _) (v.loss_nonneg _ _)

theorem control_le {δ : ℝ} (hb : 0 < B) (hd : 0 < d) (hδ : δ ≤ 1)
    (h : v.control N n d B ≤ δ) : v.drift N n ≤ 1/B ∧ v.loss N n ≤ δ := by
  unfold control at h
  refine ⟨?_, (le_add_of_nonneg_left
    (pow_nonneg (mul_nonneg hb.le (v.drift_nonneg _ _)) _)).trans h⟩
  rw [le_div_iff₀' hb]
  by_contra! hgt
  exact (one_lt_pow₀ hgt hd.ne').not_ge
    ((le_add_of_nonneg_right (v.loss_nonneg _ _)).trans (h.trans hδ))

end Chain

namespace Path

variable {H : History} (z : Path H) (k m d : ℕ) (a r : ℝ)

def control (x : H.law.Ω) : ℝ :=
  H.law.q x * (z.source x).control (radius (testNorm k a) m r) H.length d 4 +
  H.law.p x * (z.target x).control (testNorm k a) H.length d 2

def cost (x : H.law.Ω) : ℝ :=
  z.control k m d a r x + (H.law.p x + H.law.q x) * z.localError k m a x

theorem control_nonneg (x : H.law.Ω) (hx : x ∈ H.law.atoms) : 0 ≤ z.control k m d a r x :=
  add_nonneg (mul_nonneg (H.law.right x hx) (Chain.control_nonneg _ _ _ _ _ (by norm_num)))
    (mul_nonneg (H.law.left x hx) (Chain.control_nonneg _ _ _ _ _ (by norm_num)))

theorem cost_nonneg (x : H.law.Ω) (hx : x ∈ H.law.atoms) : 0 ≤ z.cost k m d a r x :=
  add_nonneg (z.control_nonneg _ _ _ _ _ x hx) (mul_nonneg
    (add_nonneg (H.law.left x hx) (H.law.right x hx)) (z.local_nonneg _ _ _ _))

theorem cost_sum {g : Finset H.law.Ω} {τ : ℝ} (hτ : τ ≤ 1/4) (hg : g ⊆ H.good τ) :
    ∑ x ∈ g, z.cost k m d a r x ≤
      (∑ x ∈ H.law.atoms, z.control k m d a r x) + 3 * z.variation k m a := by
  unfold cost
  rw [sum_add_distrib]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (hg.trans (H.subset _))
    (fun x hx _ => z.control_nonneg _ _ _ _ _ x hx)) (z.lift k m a hτ hg)

variable {z k m d a r} {x : H.law.Ω} {ε : ℝ}

theorem control_at (hp : 0 < H.law.p x) (hq : 0 < H.law.q x)
    (hr : H.law.q x ≤ 2*H.law.p x) (hd : 0 < d)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4)
    (h : z.cost k m d a r x ≤ ε * H.law.q x) :
    ((z.source x).drift (radius (testNorm k a) m r) H.length ≤ 1/4 ∧
      (z.source x).loss (radius (testNorm k a) m r) H.length ≤ ε) ∧
    ((z.target x).drift (testNorm k a) H.length ≤ 1/2 ∧
      (z.target x).loss (testNorm k a) H.length ≤ 2*ε) ∧
    z.localError k m a x ≤ ε := by
  have ho := (z.source x).control_nonneg (radius (testNorm k a) m r) H.length d 4 (by norm_num)
  have ht := (z.target x).control_nonneg (testNorm k a) H.length d 2 (by norm_num)
  have hl := z.local_nonneg k m a x
  have he := mul_nonneg (add_nonneg hp.le hq.le) hl
  unfold cost control at h
  refine ⟨Chain.control_le _ _ _ _ _ (by norm_num) hd (hε'.trans (by norm_num)) ?_,
    Chain.control_le _ _ _ _ _ (by norm_num) hd (by linarith only [hε']) ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hq
    linarith only [h, he, mul_nonneg hp.le ht]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h, he, mul_nonneg hq.le ho, mul_le_mul_of_nonneg_left hr hε]
  · apply le_of_mul_le_mul_left _ hq
    linarith only [h, mul_nonneg hq.le ho, mul_nonneg hp.le ht, mul_nonneg hp.le hl]

end Path
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

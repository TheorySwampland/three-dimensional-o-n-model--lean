module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Result
import Mathlib.Tactic

/-! The single-site inequality at one fixed past, in the Young form used
to combine the linear term of a visit with its derivative cost. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open Moderate.Sweep (first second abs_le_young)
open Moderate.Record (fresh look_mul_weight continuous_section integrable_continuous)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {S : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ S) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
  (hh : 0 < h) (hh1 : h ≤ 1) (hca : c ≠ a) (hcb : c ≠ b)

include hx hβ hs hs1 hh hh1 hca hcb in
/-- The bound of the linear term for one past, integrated over all fresh data. -/
theorem fresh_bound {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y) (hw : Continuous w')
    {η : ℝ} (hη : 0 < η) :
    |∫ q, (graft hab S σ q.1 q.2 (.inr x)).val a *
        ((graft hab S σ q.1 q.2 (.inr x)).val c -
          second c β p s h x hab S σ / first β p s h x hab S σ) *
        w ((graft hab S σ q.1 q.2 (.inr x)).val c) *
        Real.exp (pendantAction β p a b s h (graft hab S σ q.1 q.2)) ∂fresh (Vertex T) N| ≤
      ∫ q, (constant / η * (first β p s h x hab S σ ^ 2 / harmonic β p s h x hab S σ) +
          η * (((graft hab S σ q.1 q.2 (.inr x)).val a ^ 2 -
            (graft hab S σ q.1 q.2 (.inr x)).val b ^ 2) *
              w' ((graft hab S σ q.1 q.2 (.inr x)).val c) ^ 2)) *
        Real.exp (pendantAction β p a b s h (graft hab S σ q.1 q.2)) ∂fresh (Vertex T) N := by
  let H := pendantAction (N := N) β p a b s h
  have hH : Continuous H := Moderate.Site.continuous_pendant β p s h
  have hs' (k : Fin N) : Continuous fun τ : Vertex T → Spin N => (τ (.inr x)).val k :=
    (Moderate.Site.continuous_spin k).comp (continuous_apply (Sum.inr x))
  have hv : Continuous w := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  let r := second c β p s h x hab S σ / first β p s h x hab S σ
  let F (τ : Vertex T → Spin N) : ℝ := (τ (.inr x)).val a *
    (((τ (.inr x)).val c - r) * w ((τ (.inr x)).val c))
  let G (τ : Vertex T → Spin N) : ℝ := ((τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2) *
    w' ((τ (.inr x)).val c) ^ 2
  have hF : Continuous F :=
    (hs' a).mul (((hs' c).sub continuous_const).mul (hv.comp (hs' c)))
  have hG : Continuous G := (((hs' a).pow 2).sub ((hs' b).pow 2)).mul ((hw.comp (hs' c)).pow 2)
  have hX : 0 < first β p s h x hab S σ := Moderate.Site.level_pos p x hab σ hx hβ hs hs1 hh hh1
  have hW : 0 < Record.weight hab H S σ := Record.weight_pos hab hH σ
  have h1 := centered_sq_le p x hab σ hx hβ hs hs1 hh hh1 hd hw hca hcb
  have hA := harmonic_pos p x hab σ hx hβ hs hs1 hh hh1
  have h2 := abs_le_young hη (mul_pos constant_pos (div_pos (pow_pos hX 2) hA)) h1
  have e1 : ∫ q, (graft hab S σ q.1 q.2 (.inr x)).val a *
      ((graft hab S σ q.1 q.2 (.inr x)).val c - r) *
      w ((graft hab S σ q.1 q.2 (.inr x)).val c) *
      Real.exp (H (graft hab S σ q.1 q.2)) ∂fresh (Vertex T) N =
        look hab H F S σ * Record.weight hab H S σ := by
    rw [look_mul_weight hab hH]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [F]
    ring
  have i1 : Integrable (fun q : (Vertex T → Spin N) × (Vertex T → Circle) =>
      Real.exp (H (graft hab S σ q.1 q.2))) (fresh (Vertex T) N) :=
    integrable_continuous (continuous_section hab hH.rexp S σ)
  have i2 : Integrable (fun q : (Vertex T → Spin N) × (Vertex T → Circle) =>
      G (graft hab S σ q.1 q.2) * Real.exp (H (graft hab S σ q.1 q.2))) (fresh (Vertex T) N) :=
    integrable_continuous (continuous_section hab (hG.mul hH.rexp) S σ)
  have e2 : ∫ q, (constant / η * (first β p s h x hab S σ ^ 2 / harmonic β p s h x hab S σ) +
      η * G (graft hab S σ q.1 q.2)) * Real.exp (H (graft hab S σ q.1 q.2)) ∂fresh (Vertex T) N =
        (constant * (first β p s h x hab S σ ^ 2 / harmonic β p s h x hab S σ) / η + η * look hab H G S σ) *
          Record.weight hab H S σ := by
    rw [add_mul, mul_assoc η, look_mul_weight hab hH, Record.weight, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    ring
  refine le_of_eq_of_le (congrArg abs e1) (le_of_le_of_eq ?_ e2.symm)
  rw [abs_mul, abs_of_pos hW]
  exact mul_le_mul_of_nonneg_right h2 hW.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

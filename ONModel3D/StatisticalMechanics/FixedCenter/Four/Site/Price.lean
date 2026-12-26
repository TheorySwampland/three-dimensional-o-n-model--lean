module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantStep
import Mathlib.Tactic

/-! Bounds on the set where the current step is used. An earlier scan
may already have recorded the site outside this set. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Record (fresh Levels)
open Moderate.Sweep (Table outer first second Smooth linear smooth_section)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b)
  (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (hca : c ≠ a) (hcb : c ≠ b) {R : (Vertex T → Spin N) → Finset (Vertex T)}

def ceiling (N : ℕ+) (h : ℝ) : ℝ := 1 / (Real.exp (-5) * h / (N : ℕ)) ^ 2

theorem ceiling_nonneg (N : ℕ+) (h : ℝ) : 0 ≤ ceiling N h := by unfold ceiling; positivity

include hβ hs hs1 hh hh1 in
theorem price_bounds {S : Finset (Vertex T)} (σ : Vertex T → Spin N) (hx : .inr x ∉ S) :
    0 ≤ first β p s h x hab S σ ^ 2 / harmonic β p s h x hab S σ ∧
      first β p s h x hab S σ ^ 2 / harmonic β p s h x hab S σ ≤ ceiling N h := by
  have hn : (0:ℝ) < (N : ℕ) := Nat.cast_pos.mpr N.pos
  have hl := div_pos (mul_pos (Real.exp_pos (-5)) hh) hn
  have hX : 0 < first β p s h x hab S σ := Moderate.Site.level_pos p x hab σ hx hβ hs hs1 hh hh1
  have hA := harmonic_pos p x hab σ hx hβ hs hs1 hh hh1
  refine ⟨div_nonneg (sq_nonneg _) hA.le, ?_⟩
  calc
    _ ≤ first β p s h x hab S σ ^ 2 / first β p s h x hab S σ ^ 4 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hX _) (first_pow_four p x hab σ hβ hs hh.le)
    _ = 1 / first β p s h x hab S σ ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (pow_pos hl _)
      (pow_le_pow_left₀ hl.le (Moderate.Site.level_lower p x hab σ hx hβ hs hs1 hh.le hh1) 2)

include hβ hs hs1 hh hh1 hca in
theorem abs_ratio {S : Finset (Vertex T)} (σ : Vertex T → Spin N) (hx : .inr x ∉ S) :
    |second c β p s h x hab S σ / first β p s h x hab S σ| ≤ 1 := by
  have hX : 0 < first β p s h x hab S σ := Moderate.Site.level_pos p x hab σ hx hβ hs hs1 hh hh1
  rw [abs_div, abs_of_pos hX, div_le_one hX]
  exact Moderate.Site.abs_cross_le p x hab σ hx hβ hs hs1 hh.le hh1 hca.symm

variable (β s h) in
def price (R : (Vertex T → Spin N) → Finset (Vertex T)) (η : ℝ)
    (w' : Table (Vertex T) (Residual a b) → ℝ) (σ : Vertex T → Spin N) : ℝ :=
  constant / η * (first β p s h x hab (R σ) σ ^ 2 / harmonic β p s h x hab (R σ) σ) +
    η * (((σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2) * w' (outer a b σ) ^ 2)

variable {A : Set (Table (Vertex T) (Residual a b))}
  (hv : ∀ σ, outer a b σ ∈ A → .inr x ∉ R σ) (hR : Adapted a b R)
  (hA : ∀ σ τ : Vertex T → Spin N, (∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) →
    (outer a b τ ∈ A ↔ outer a b σ ∈ A))
  {w w' w'' : Table (Vertex T) (Residual a b) → ℝ}
  (h1 : Smooth (.inr x, ⟨c, hca, hcb⟩) w w') (h2 : Smooth (.inr x, ⟨c, hca, hcb⟩) w' w'')
  (hw : ∀ σ : Vertex T → Spin N, outer a b σ ∈ A → ∀ z' : Table (Vertex T) (Residual a b),
    (∀ i ∈ R σ, ∀ k, outer a b σ (i, k) = z' (i, k)) →
      outer a b σ (.inr x, ⟨c, hca, hcb⟩) = z' (.inr x, ⟨c, hca, hcb⟩) →
        w (outer a b σ) = w z' ∧ w' (outer a b σ) = w' z')
  {η : ℝ} (hη : 0 < η)

include hβ hs hs1 hh hh1 hv hR hA h1 h2 hw hη in
theorem fresh_visit (σ : Vertex T → Spin N) :
    |∫ q, (outer a b ⁻¹' A).indicator (linear β p s h x hab ⟨hca, hcb⟩ R w)
        (graft hab (R σ) σ q.1 q.2) *
          Real.exp (pendantAction β p a b s h (graft hab (R σ) σ q.1 q.2)) ∂fresh (Vertex T) N| ≤
      ∫ q, (outer a b ⁻¹' A).indicator (price β p s h x hab R η w') (graft hab (R σ) σ q.1 q.2) *
        Real.exp (pendantAction β p a b s h (graft hab (R σ) σ q.1 q.2)) ∂fresh (Vertex T) N := by
  let κ : Vertex T × Residual a b := (.inr x, ⟨c, hca, hcb⟩)
  have hg (q : (Vertex T → Spin N) × (Vertex T → Circle)) (i : Vertex T) (hi : i ∈ R σ) :
      spinProj a b (σ i) = spinProj a b (graft hab (R σ) σ q.1 q.2 i) :=
    (Record.spinProj_graft hab hi σ q.1 q.2).symm
  have hr (q : (Vertex T → Spin N) × (Vertex T → Circle)) : R (graft hab (R σ) σ q.1 q.2) = R σ :=
    hR σ _ (hg q)
  by_cases hσ : outer a b σ ∈ A
  · have hq (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        graft hab (R σ) σ q.1 q.2 ∈ outer a b ⁻¹' A := (hA σ _ (hg q)).mpr hσ
    let f (y : ℝ) : ℝ := w (Function.update (outer a b σ) κ y)
    let f' (y : ℝ) : ℝ := w' (Function.update (outer a b σ) κ y)
    have hd (y : ℝ) : HasDerivAt f (f' y) y := smooth_section h1 _ y
    have hf : Continuous f' := continuous_iff_continuousAt.mpr fun y =>
      (smooth_section h2 (outer a b σ) y).continuousAt
    have hu (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        w (outer a b (graft hab (R σ) σ q.1 q.2)) =
            f ((graft hab (R σ) σ q.1 q.2 (.inr x)).val c) ∧
          w' (outer a b (graft hab (R σ) σ q.1 q.2)) =
            f' ((graft hab (R σ) σ q.1 q.2 (.inr x)).val c) := by
      refine hw _ (hq q) _ (fun i hi k => ?_) ?_
      · rw [hr] at hi
        have hn : (i, k) ≠ κ := fun he => hv σ hσ (by
          have h3 : i = .inr x := congrArg Prod.fst he
          rwa [h3] at hi)
        rw [Function.update_of_ne hn]
        exact congrArg (fun u : Disc a b => u.val k) (hg q i hi).symm
      · exact (Function.update_self κ _ (outer a b σ)).symm
    have h3 := fresh_bound p x hab σ (hv σ hσ) hβ hs hs1 hh hh1 hca hcb hd hf hη
    have e1 (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        first β p s h x hab (R σ) (graft hab (R σ) σ q.1 q.2) = first β p s h x hab (R σ) σ :=
      (Record.known_look hab).graft hab σ q.1 q.2
    have e2 (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        second c β p s h x hab (R σ) (graft hab (R σ) σ q.1 q.2) =
          second c β p s h x hab (R σ) σ := (Record.known_look hab).graft hab σ q.1 q.2
    have e3 (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        harmonic β p s h x hab (R σ) (graft hab (R σ) σ q.1 q.2) =
          harmonic β p s h x hab (R σ) σ := (Record.known_look hab).graft hab σ q.1 q.2
    simp only [Set.indicator_of_mem (hq _), linear, price, hr, e1, e2, e3, (hu _).1, (hu _).2]
    exact h3
  · have hq (q : (Vertex T → Spin N) × (Vertex T → Circle)) :
        graft hab (R σ) σ q.1 q.2 ∉ outer a b ⁻¹' A := fun h3 => hσ ((hA σ _ (hg q)).mp h3)
    simp only [Set.indicator_of_notMem (hq _), zero_mul, integral_zero, abs_zero, le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

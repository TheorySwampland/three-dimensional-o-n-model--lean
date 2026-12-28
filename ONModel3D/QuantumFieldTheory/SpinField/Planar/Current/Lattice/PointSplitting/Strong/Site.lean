module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Pair
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current

/-!
# A moving pair among spins, with its two ends

The site of a pair is the start of its rounded midpoint. Both ends are
within half a spacing of the physical ends. The mixed correlation is a
factor times the difference of the two colorings of the ends.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Insertion (word)
open StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {n : ℕ}

/-- One moving pair followed by spins of fixed colors. -/
def slots (ξ : ℕ → Site) (l : Fin n → Fin 2) : Fin (n + 1) → Slot :=
  Fin.cons (.inr (.pair ξ)) (.inl ∘ l)

/-- Half of the physical displacement. -/
def half (a : Spacing) (ξ : Site) : Point 2 := (a.val / 2) • displacement ξ

/-- The site assigned to each slot. -/
def place (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (l : Fin n → Fin 2) (x : Config 2 (n + 1)) :
    Fin (n + 1) → Site := fun j => site a k (slots ξ l j) (x j)

theorem round_near (b : Spacing) (s v : ℝ) :
    |b.val * (round (s / b.val - v / 2) : ℝ) - (s - b.val / 2 * v)| ≤ b.val / 2 := by
  have hb : 0 < b.val := b.property
  have hr := abs_sub_round (s / b.val - v / 2)
  have he : b.val * (round (s / b.val - v / 2) : ℝ) - (s - b.val / 2 * v) =
      -(b.val * (s / b.val - v / 2 - round (s / b.val - v / 2))) := by
    have hs : b.val * (s / b.val) = s := mul_div_cancel₀ s hb.ne'
    linear_combination hs
  rw [he, abs_neg, abs_mul, abs_of_pos hb]
  calc
    _ ≤ b.val * (1 / 2) := mul_le_mul_of_nonneg_left hr hb.le
    _ = _ := by ring

theorem start_near (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (x : Point 2) :
    ‖position a (site a k (.inr (.pair ξ)) x) - (x - half a (ξ k))‖ ≤ a.val / 2 :=
  (pi_norm_le_iff_of_nonneg (half_pos a.property).le).mpr fun i =>
    round_near a (x i) (displacement (ξ k) i)

theorem stop_near (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (x : Point 2) :
    ‖position a (site a k (.inr (.pair ξ)) x + ξ k) - (x + half a (ξ k))‖ ≤ a.val / 2 := by
  have he : position a (site a k (.inr (.pair ξ)) x + ξ k) - (x + half a (ξ k)) =
      position a (site a k (.inr (.pair ξ)) x) - (x - half a (ξ k)) := by
    funext i
    change a.val * ((site a k (.inr (.pair ξ)) x i + ξ k i : ℤ) : ℝ) -
      (x i + a.val / 2 * (ξ k i : ℝ)) = a.val * (site a k (.inr (.pair ξ)) x i : ℝ) -
        (x i - a.val / 2 * (ξ k i : ℝ))
    push_cast
    ring
  rw [he]
  exact start_near a k ξ x

theorem spin_near (a : Spacing) (k : ℕ) (i : Fin 2) (x : Point 2) :
    ‖position a (site a k (.inl i) x) - x‖ ≤ a.val / 2 :=
  (pi_norm_le_iff_of_nonneg (half_pos a.property).le).mpr fun j => by
    have h := round_near a (x j) 0
    rw [mul_zero, sub_zero] at h
    exact h

/-- The two ends of the pair followed by the spins. -/
def tips (η : Site) (p : Fin (n + 1) → Site) : Fin (n + 2) → Site :=
  Fin.cons (p 0) (Fin.cons (p 0 + η) (Fin.tail p))

private theorem continuous_component (x : Site) (i : Fin 2) :
    Continuous fun σ : SpinConfiguration 2 => (σ x).val i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (Stiffness.Ward.continuous_site x)

private theorem integrable_word (l : Fin n → Fin 2) (x : Fin n → Site) :
    Integrable (fun σ : SpinConfiguration 2 => ∏ j, (σ (x j)).val (l j)) ν.toMeasure :=
  Stiffness.Ward.integrable_of_continuous
    (continuous_finsetProd _ fun j _ => continuous_component (x j) (l j))

/-- The determinant is the difference of two spin moments. -/
theorem correlation_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (l : Fin n → Fin 2) (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (observable ν z k) a (slots ξ l) p =
      a.val⁻¹ ^ 2 * factor ν (ξ k) * (z a).val ^ n *
        (spinMoment ν (word 0 1 l) (tips (ξ k) p) - spinMoment ν (word 1 0 l) (tips (ξ k) p)) := by
  simp only [spinMoment, latticeCorrelation]
  rw [← integral_sub (integrable_word _ _) (integrable_word _ _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hs (i : Fin n) : observable ν z k a (slots ξ l i.succ) (p i.succ) σ =
      (z a).val * (σ (p i.succ)).val (l i) := by
    simp [observable, slots, spinValue, Pi.single_apply]
  have hp : observable ν z k a (slots ξ l 0) (p 0) σ =
      a.val⁻¹ ^ 2 * (factor ν (ξ k) * ((σ (p 0)).val 0 * (σ (p 0 + ξ k)).val 1 -
        (σ (p 0)).val 1 * (σ (p 0 + ξ k)).val 0)) := rfl
  have h₁ : ∏ m, (σ (tips (ξ k) p m)).val (Insertion.word 0 1 l m) =
      (σ (p 0)).val 0 * ((σ (p 0 + ξ k)).val 1 * ∏ m, (σ (p m.succ)).val (l m)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rfl
  have h₂ : ∏ m, (σ (tips (ξ k) p m)).val (Insertion.word 1 0 l m) =
      (σ (p 0)).val 1 * ((σ (p 0 + ξ k)).val 0 * ∏ m, (σ (p m.succ)).val (l m)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rfl
  dsimp only
  rw [Fin.prod_univ_succ, hp, h₁, h₂]
  simp only [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end

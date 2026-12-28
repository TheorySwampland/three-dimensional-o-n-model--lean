module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Recovery
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A signed one-step inequality with a sufficiently small quadratic
remainder pays for the full squared amplitude on every inner interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Finset

/-- The allowed relative error is fixed before the exponential rate. -/
def tolerance (g : ℝ) : ℝ := g / (2 * coefficient)

theorem tolerance_pos {g : ℝ} (hg : 0 < g) : 0 < tolerance g :=
  div_pos hg (mul_pos two_pos coefficient_pos)

/-- Only the active sites have a strictly positive leading term. -/
def Signed (b a : ℝ → ℝ) (G : ℕ → ℝ) (κ g ε : ℝ) (j : ℕ) : Prop :=
  g * activeCost b a κ j ≤ G (j + 1) - G j + ε * a j ^ 2

variable {b a : ℝ → ℝ} {G : ℕ → ℝ} {t₀ β ν L R κ B g ε : ℝ} {p r : ℕ}

theorem sum_signed (hpr : p ≤ r) (hs : ∀ j ∈ Ico p r, Signed b a G κ g ε j) :
    g * (∑ j ∈ Ico p r, activeCost b a κ j) ≤ G r - G p + ε * squares a p r := by
  have h := sum_le_sum (s := Ico p r) (f := fun j : ℕ => g * activeCost b a κ j)
    (g := fun j : ℕ => G (j + 1) - G j + ε * a j ^ 2) hs
  rw [sum_add_distrib, sum_Ico_sub G hpr, ← mul_sum, ← mul_sum] at h
  exact h

/-- The factor in front of the recovered sum is independent of the
window rate. Its reciprocal sets the tolerance in the signed step. -/
theorem Width.increment (hw : Width b t₀ β ν L R κ) (hκ : 0 < κ)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (he : Slow β ν L) (hL : L ≤ p) (hR : (r : ℝ) ≤ R) (hpr : p ≤ r) (hg : 0 < g)
    (hs : ∀ j ∈ Ico p r, Signed b (amplitude b t₀ β ν L R) G κ g (tolerance g) j) :
    tolerance g * squares (amplitude b t₀ β ν L R) p r ≤ G r - G p +
      2 * tolerance g * loss ν * (squares (sigma β ν L R) p r +
        exponential b t₀ ν p ^ 2 + exponential b t₀ ν r ^ 2) := by
  have hm := mul_le_mul_of_nonneg_left (hw.recovery hκ hν hν' hb hB he hL hR)
    (mul_pos two_pos (tolerance_pos hg)).le
  have heq : 2 * tolerance g * coefficient = g := by
    rw [mul_right_comm, tolerance, mul_div_cancel₀ _ (mul_pos two_pos coefficient_pos).ne']
  rw [mul_add, ← mul_assoc, heq, ← mul_assoc] at hm
  linarith only [hm, sum_signed hpr hs]

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}

/-- The estimates on an actual late visit are required only on the
sites where they are used. In particular the signed estimate at the
final reading time is unnecessary. -/
structure Step (E : Correction Y F O m b t₀) (κ g : ℝ) : Prop where
  width_gain : 0 < κ
  step_gain : 0 < g
  small : E.ν ≤ 1
  depth : 0 ≤ E.D
  slow : ∀ L ≥ E.T, Slow E.β E.ν L
  width : ∀ (L R : ℝ), E.T ≤ L → (∀ s ∈ Set.Icc L R, Y s ∈ O) →
    Width b t₀ E.β E.ν L R κ
  signed : ∀ (L R : ℝ), E.T ≤ L → (∀ s ∈ Set.Icc L R, Y s ∈ O) →
    ∀ j : ℕ, E.D ≤ (j : ℝ) - L → E.D ≤ R - (j + 1 : ℕ) →
      Signed b (amplitude b t₀ E.β E.ν L R) (E.G L R) κ g (tolerance g) j

theorem Step.increment {E : Correction Y F O m b t₀} (h : Step E κ g) :
    Increment E (tolerance g) (2 * tolerance g * loss E.ν) := by
  have ht := tolerance_pos h.step_gain
  refine ⟨ht, (mul_pos (mul_pos two_pos ht) (loss_pos E.rate)).le, ?_⟩
  intro L R hT hO p r hpr hp hr
  apply (h.width L R hT hO).increment h.width_gain E.rate h.small E.nonneg E.bound
    (h.slow L hT) (sub_nonneg.mp (h.depth.trans hp)) (sub_nonneg.mp (h.depth.trans hr))
    hpr h.step_gain
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
  exact h.signed L R hT hO j (hp.trans (sub_le_sub_right (Nat.cast_le.mpr hj₁) _))
    (hr.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hj₂)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

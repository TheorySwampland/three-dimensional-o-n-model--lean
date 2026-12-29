module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common exterior kernel for the plane law and its weighted counterpart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Finset MeasureTheory UniqueCFT.Entropy
open Equator.Loop.Time.Light.Wave
open Equator.Prior.Square (shannon)
open Recovery.Plane.Hole
open scoped Real

/-- Only the exterior kernel and three test inequalities are retained.
The same kernel acts in both laws, also on null records. -/
def Screened {Ω W X Z : Type} [MeasurableSpace Ω] [Fintype X]
    (ρ : Measure Ω) (A : Ω → ℝ) (w : Ω → W) (x : Ω → X) (z : W → Z) (C δ : ℝ) : Prop :=
  ∃ b : Z → X → ℝ, (∀ j i, 0 ≤ b j i) ∧ (∀ j, ∑ i, b j i = 1) ∧
    (∀ f : W → X → ℝ, (∀ u v, |f u v| ≤ 1) →
      |(∫ ω, f (w ω) (x ω) ∂ρ) -
        ∫ ω, ∑ i, b (z (w ω)) i * f (w ω) i ∂ρ| ≤ δ) ∧
    (∀ f : W → X → ℝ, (∀ u v, |f u v| ≤ 1) →
      |(∫ ω, A ω * f (w ω) (x ω) ∂ρ) -
        ∫ ω, A ω * (∑ i, b (z (w ω)) i * f (w ω) i) ∂ρ| ≤ (5 + 2*C)*δ) ∧
    ∀ f : Z → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
      (∫ ω, A ω * f (z (w ω)) ∂ρ) ≤ C * (∫ ω, f (z (w ω)) ∂ρ) + 2*δ

theorem information_tolerance {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ 2*√ε ≤ δ ∧ 2*√ε*B ≤ δ := by
  let a := δ / (2*(B+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2,sq_pos_of_pos ha,?_⟩
  rw [Real.sqrt_sq ha.le]
  have he : 2*a*(B+1) = δ := by unfold a; field_simp
  constructor <;> nlinarith only [he,ha,mul_nonneg ha.le hB]

variable {α Ω : Type} [DecidableEq α] {Z S W X U Y : Finset α}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {g : Ω → α → Bool} {A : Ω → ℝ}
    {W' X' Z' : Type} [Fintype X']

/-- Forget the hidden part of the inner record and change the
names of the annulus and exterior coordinates. -/
theorem screened_of_finite (μ : ProbabilityMeasure (α → Bool))
    (hg : MeasurePreserving g ρ μ.toMeasure) (hd : Disjoint W X)
    (hu : U ∪ Z = W) (hy : Y ∪ S = W) (hz : Z ⊆ S) (hs : S ⊆ W)
    {γ ε C δ B : ℝ} (hγ : cmi (shannon μ) U Z X ≤ γ) (hε : cmi (shannon μ) Y S X ≤ ε)
    (hA : Integrable A ρ) (hA₀ : ∀ ω, 0 ≤ A ω) (hC : 0 ≤ C)
    (ht : ∀ f : Pattern S → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 2) →
      (∫ ω, A ω * f (readPattern S (g ω)) ∂ρ) ≤
        C * (∫ ω, f (readPattern S (g ω)) ∂ρ) + 2*δ)
    {a : Pattern W → ℝ} (hB : 0 ≤ B) (ha : ∀ w, |a w| ≤ B)
    (he : (∫ ω, |A ω - a (readPattern W (g ω))| ∂ρ) ≤ δ)
    (h₁ : 2*√γ ≤ δ) (h₂ : 2*√ε ≤ δ) (h₃ : 2*√ε*B ≤ δ)
    (project : Pattern W → W') (ex : Pattern X ≃ X') (ez : Pattern Z ≃ Z') (z : W' → Z')
    (hz' : ∀ u, z (project u) = ez (restrictBits (hz.trans hs) u)) :
    Screened ρ A (fun ω => project (readPattern W (g ω)))
      (fun ω => ex (readPattern X (g ω))) z C δ := by
  let b (j : Z') (i : X') := Entropy.conditional μ (ez.symm j) (ex.symm i)
  have sum (j) : ∑ i, b j i = 1 := by
    rw [← ex.sum_comp]
    simp only [b,Equiv.symm_apply_apply]
    exact Distant.conditional_total μ _ _
  have hsum (f : W' → X' → ℝ) (u : Pattern W) :
      (∑ i, b (z (project u)) i * f (project u) i) =
        forecast μ (hz.trans hs) (fun w x => f (project w) (ex x)) u := by
    rw [← ex.sum_comp,hz' u]
    simp only [b,Equiv.symm_apply_apply,forecast]
  refine ⟨b,fun _ _ => Entropy.conditional_nonneg μ _ _,sum,?_,?_,?_⟩
  · intro f hf
    simp only [hsum]
    have h := resample_integral μ hg hd hu (hz.trans hs) hγ zero_le_one
      (F := fun u x => f (project u) (ex x)) (fun _ _ => hf _ _)
    rw [mul_one] at h
    exact h.trans h₁
  · intro f hf
    simp only [hsum]
    exact tilted_resample μ hg hd hu hy hz hs hγ hε hA hA₀ hC ht hB ha he h₁ h₂ h₃
      (F := fun u x => f (project u) (ex x)) (fun _ _ => hf _ _)
  · intro f hf
    simp only [hz']
    exact ht (fun s => f (ez (restrictBits hz s)))
      (fun _ => ⟨(hf _).1,(hf _).2.trans one_le_two⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end

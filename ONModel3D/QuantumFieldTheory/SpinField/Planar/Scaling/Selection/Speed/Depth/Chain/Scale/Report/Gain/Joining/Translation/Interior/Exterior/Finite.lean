module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Point
import Mathlib.Tactic.Positivity

/-! Select one scalar price for the finite family of projections. The template cutoff is common to all projections and table indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Joint.Density.Annulus (crown)
open Acceleration.Start.Transfer (amount)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ J ι : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [Fintype ι]
    {F G : Frame κ} {W : Flow.Family → ℝ} {Z : Flow.Family → J}
    {c C : ℝ} {η : Wide} {w : Flow.Family} {q : Flow.Sphere} {n : ℕ}

set_option maxHeartbeats 1000000

variable {f : ι → Flow.Family → ℝ} {φ : ι → Module.Dual ℝ J}
    {b : Book κ} {D : Module.End J (κ → J)} {K : Point 2 → Space J →ₗ[J] J}

omit [Fintype κ] in
theorem finite_word
    (h : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, Acceleration.Start.Transfer.amount c x * |f l x| ≤
      C * load G.ratio.val G.cost η.val x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l x, Acceleration.Start.Transfer.amount c x * |f l x| ≤
      C * load G.ratio.val G.cost η.val x := by
  choose C _ hh using h
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 0 D,le_max_left ..,fun l x => (hh l x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    ((show C l ≤ D from hD ⟨l,rfl⟩).trans (le_max_right ..))
    (load_pos G.ratio.property G.cost_pos _ _).le

omit [Fintype κ] in
theorem finite_front
    (h : ∀ l, ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ (i k : κ) (g : Flow.Sphere), g.1 = 0 →
      ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |φ l (K y (b.front J g i) * Book.entry D i k)| ≤ B*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6) :
    ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ i k l (g : Flow.Sphere), g.1 = 0 →
      ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
      |φ l (K y (b.front J g i) * Book.entry D i k)| ≤ B*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6 := by
  choose R B _ _ hh using h
  obtain ⟨U,hU⟩ := (Set.finite_range R).bddAbove
  obtain ⟨V,hV⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 1 U,max 0 V,le_max_left ..,le_max_left ..,fun i k l g hg y hy => ?_⟩
  have h₁ : R l ≤ max 1 U := (hU ⟨l,rfl⟩).trans (le_max_right ..)
  have h₂ : B l ≤ max 0 V := (hV ⟨l,rfl⟩).trans (le_max_right ..)
  exact (hh l i k g hg y ((mul_le_mul_of_nonneg_right h₁ g.2.property.le).trans hy)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (pow_pos g.2.property 3).le)
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end

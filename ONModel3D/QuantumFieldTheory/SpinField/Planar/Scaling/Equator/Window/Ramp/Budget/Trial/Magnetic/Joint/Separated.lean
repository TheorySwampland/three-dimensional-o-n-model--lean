module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Record

/-! # Separating the observed signals on the two sides of a pinned wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

/-- The inner record `(D,A)` and its complement in the full record
`(E,B)` do not use any common spin. -/
structure Separated (T : Finset Site) (D E : Finset White.Tag) (A B : Finset Tag) : Prop where
  white : D ⊆ E
  signs : A ⊆ B
  white_in : ∀ j ∈ D, j.1 ∈ T
  signs_in : ∀ j ∈ A, j.2.1 ⊆ T
  white_out : ∀ j ∈ E \ D, j.1 ∉ T
  signs_out : ∀ j ∈ B \ A, Disjoint j.2.1 T

variable {T : Finset Site} {D E : Finset White.Tag} {A B : Finset Tag}

theorem likelihood_congr (X : ℝ) (D : Finset White.Tag) (A : Finset Tag) (p : Output)
    {σ τ : Channel.Field} (hw : ∀ j ∈ D, σ j.1 = τ j.1)
    (hs : ∀ j ∈ A, ∀ x ∈ j.2.1, σ x = τ x) :
    likelihood X D A σ p = likelihood X D A τ p := by
  have hf : factor A ((σ,p.1),p.2) = factor A ((τ,p.1),p.2) := by
    refine prod_congr rfl fun j hj => ?_
    simp only [channel,Relay.trial,Relay.reading_congr (hs j hj)]
  have he : gaussian X D p.1 σ = gaussian X D p.1 τ :=
    congrArg Real.exp (sum_congr rfl fun j hj =>
      White.entry_on (x := (σ,p.1)) (y := (τ,p.1)) (j := j) (hw j hj) rfl)
  exact congrArg₂ (· * ·) hf he

theorem likelihood_union (X : ℝ) (hw : Disjoint D E) (hs : Disjoint A B)
    (σ : Channel.Field) (p : Output) :
    likelihood X (D ∪ E) (A ∪ B) σ p =
      likelihood X D A σ p * likelihood X E B σ p := by
  simp only [likelihood,gaussian,factor,prod_union hs,sum_union hw,Real.exp_add]
  ac_rfl

namespace Separated

variable (h : Separated T D E A B)
include h

theorem split (X : ℝ) (σ : Channel.Field) (p : Output) :
    likelihood X E B σ p =
      likelihood X D A σ p * likelihood X (E \ D) (B \ A) σ p := by
  rw [← likelihood_union X Finset.disjoint_sdiff Finset.disjoint_sdiff,
    union_sdiff_of_subset h.white,union_sdiff_of_subset h.signs]

theorem inside (X : ℝ) (p : Output) (σ τ : Channel.Field)
    (he : ∀ i ∈ T, σ i = τ i) :
    likelihood X D A σ p = likelihood X D A τ p :=
  likelihood_congr X D A p (fun _ hj => he _ (h.white_in _ hj))
    (fun j hj i hi => he i (h.signs_in j hj hi))

theorem outside (X : ℝ) (p : Output) (σ τ : Channel.Field)
    (he : ∀ i ∉ T, σ i = τ i) :
    likelihood X (E \ D) (B \ A) σ p = likelihood X (E \ D) (B \ A) τ p :=
  likelihood_congr X _ _ p (fun _ hj => he _ (h.white_out _ hj))
    (fun j hj i hi => he i (disjoint_left.mp (h.signs_out j hj) hi))

end Separated

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

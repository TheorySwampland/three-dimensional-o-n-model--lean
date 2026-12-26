module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Board

/-! Predictable tests for the two copies of the pair tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable (P : Board μ s w R K J)

variable (f : ℕ → Record K → Prop) (a δ : ℝ)

/-- Every cost up to this prefix. Each diagonal combines the common upper
matrix and the cumulative losses. -/
def inside (k : ℕ) (ξ : Record K) : Prop :=
  k < K → (∀ I, P.charge a I k ξ < width δ I) ∧
    (∀ I I', P.stack I I' k ξ < width δ I * width δ I') ∧ f k ξ

theorem known_inside (hf : ∀ k, Known k (f k)) (k : ℕ) : Known k (P.inside f a δ k) := by
  intro ξ η h
  simp only [inside,P.known_charge a _ k ξ η h,P.known_stack _ _ k ξ η h,hf k ξ η h]

theorem final_inside (ξ : Record K) : P.inside f a δ K ξ := fun hk => absurd hk (lt_irrefl _)

open scoped Classical in
/-- Read prices through the common stop. -/
def price (S : Low.Stop P.T) : Price K R where
  diag := fun I ξ => P.charge a I (S.time ξ) ξ
  heat := fun I I' ξ => P.stack I I' (S.time ξ) ξ
  bad := fun ξ => if f (S.time ξ) ξ then 0 else 1
  diag_nonneg := fun _ _ => le_max_left _ _
  heat_nonneg := fun _ _ _ => Schatten.norm_nonneg _ _
  bad_nonneg := fun _ => by split_ifs <;> norm_num

theorem reached (S : Low.Stop P.T) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (ξ : Record K)
    (h : ¬P.inside f a δ (S.time ξ) ξ) :
    let W := (P.price f a S).tests hp δ ht
    ∃ i, W.level i ≤ W.X i ξ := by
  classical
  refine Price.reach _ _ _ _ ξ ?_
  by_cases h₁ : ∀ I, P.charge a I (S.time ξ) ξ < width δ I
  · by_cases h₂ : ∀ I I', P.stack I I' (S.time ξ) ξ < width δ I * width δ I'
    · have h₃ : ¬ f (S.time ξ) ξ := fun h₃ => h (fun _ => ⟨h₁,h₂,h₃⟩)
      exact Or.inr (Or.inr (by simp [price,h₃]))
    · obtain ⟨I,hI⟩ := not_forall.mp h₂
      obtain ⟨I',hI'⟩ := not_forall.mp hI
      exact Or.inr (Or.inl ⟨I,I',le_of_not_gt hI'⟩)
  · obtain ⟨I,hI⟩ := not_forall.mp h₁
    exact Or.inl ⟨I,le_of_not_gt hI⟩

/-- The unmarked diagonal may have a fixed initial contribution. -/
def allowance (a : ℝ) (I : Mark R) : ℝ := I.elim a fun _ => 0

theorem common_le_charge (I : Mark R) (k : ℕ) (ξ : Record K) :
    common (P.current I ξ) k ≤ P.charge a I k ξ + allowance a I :=
  sub_le_iff_le_add.mp ((sub_le_sub (le_max_left _ _) le_rfl).trans (le_max_right _ _))

theorem waste_le_charge (I : Mark R) (k : ℕ) (ξ : Record K) :
    P.waste I k ξ ≤ P.charge a I k ξ + allowance a I :=
  sub_le_iff_le_add.mp ((sub_le_sub (le_max_right _ _) le_rfl).trans (le_max_right _ _))

theorem allowance_le {a : ℝ} (ha : 0 ≤ a) (q : ℝ) (I : Mark R) :
    allowance a I ≤ a * I.size^q := by
  rcases I with _ | I
  · simp [allowance,Mark.size]
  · exact mul_nonneg ha (Real.rpow_nonneg (Mark.size_pos _).le _)

theorem allowance_nonneg {a : ℝ} (ha : 0 ≤ a) (I : Mark R) : 0 ≤ allowance a I := by
  rcases I with _ | I
  exacts [ha,le_rfl]

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end

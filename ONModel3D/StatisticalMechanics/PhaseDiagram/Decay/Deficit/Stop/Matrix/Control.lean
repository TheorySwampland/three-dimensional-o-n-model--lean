module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Segment

/-! Combining the estimates used by any given projection of the paired tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

/-- Costs common to all selected groups on the two marked sides. -/
structure Controlled (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (p δ B ζ C₀ X : ℝ) (b : Mode) : Prop where
  stop : AtStop (P := P) S act
  hp : 2 ≤ p
  hδ : 0 ≤ δ
  hB : 1 ≤ B
  hX : 1 ≤ X
  heat : HeatBound S P.Q P.site P.m J P.Λ p δ B X
  loss : ∀ I, One S.chance.tree p δ B X I (fun ξ => P.waste I (S.time ξ) ξ)
  column : P.Column S act p δ B X
  frame : P.Frame S act p δ B X b
  divided : ∀ I I', ∃ f, Two S.chance.tree p δ B X I I' f ∧
    Cut.Divided S.chance.tree K ζ C₀ act (driftBlock P.site P.m J P.Λ I I' (P.F S)) f

variable {p δ B a C D e ζ C₀ X : ℝ} {b : Mode} {I I' : Mark R}

theorem controlled (hp : Fitted p) (b : Mode) (C : ℝ) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    ∃ X ≥ 1, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop} {δ B e ζ C₀ : ℝ},
      P.Budget S act p δ B a C D → e ≤ 1 → DriftBound S P.Q P.site P.m J P.Λ act p δ B e ζ C₀ →
      P.Controlled S act p δ B ζ C₀ X b := by
  obtain ⟨Y,hY,hy⟩ := column a C D ha
  obtain ⟨Z,hZ,hz⟩ := frame hp b a C D ha hD
  let X := 3+lastCost a C D+Y+Z
  have hl : 0 ≤ lastCost a C D := by unfold lastCost; positivity
  have hX : 3 ≤ X := by unfold X; linarith
  refine ⟨X,by linarith,fun {Ω} _ {μ s w K J R P S act δ B e ζ C₀} h he hd => ?_⟩
  have hB := zero_le_one.trans h.hB
  refine ⟨h.stop,h.hp,h.hδ,h.hB,by linarith,fun I I' => (h.heat I I').mono hB hX,
    fun I => (h.loss I).mono hB (by unfold X; linarith),fun I => ?_,fun I I' => ?_,fun I I' => ?_⟩
  · obtain ⟨M,hM,h₁,h₂⟩ := hy h I
    exact ⟨M,hM,h₁,h₂.mono hB (by unfold X; linarith)⟩
  · obtain ⟨f,hf,h₁,h₂⟩ := hz h I I'
    exact ⟨f,hf,h₁,h₂.trans (mul_le_mul_of_nonneg_right (by unfold X; linarith)
      (b.size_pos (zero_lt_one.trans_le h.hB) _ _ _).le)⟩
  · obtain ⟨f,hf,_,h₁⟩ := hd (P.F S) (fun k ξ _ => P.F_eq S k ξ) I I'
    exact ⟨f,hf.mono hB (by linarith),h₁⟩

namespace Controlled

variable (h : P.Controlled S act p δ B ζ C₀ X b)

include h in
theorem with_row {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ I.size^δ)
    {Y : Record K → ℝ} (hy : One S.chance.tree p δ B X I' Y) :
    S.chance.tree.moment (b.order p) (fun ξ => u * Y ξ) ≤ X * b.size δ B I I' := by
  have hp := zero_lt_two.trans_le h.hp
  have h₁ : One S.chance.tree p δ B 1 I (fun _ => u) :=
    One.of_const hp h.hB zero_le_one h.hδ (fun _ => hu) fun _ => by rw [one_mul]; exact hu'
  simpa only [one_mul] using b.of_two (h₁.mul hp zero_le_one (zero_le_one.trans h.hX) hy)

theorem projected (h : P.Controlled S act p δ B ζ C₀ X b)
    {χ : Cell J K ↥(slab s w R) → ℝ} (hc : Project χ (P.coeff I)) (I' : Mark R) :
    S.chance.tree.moment (b.order p) (fun ξ => norm 4 (Schatten.stack K fun k =>
      raise Report.final χ (P.coeff I') Report.table k (held (live act) P.H k ξ))) ≤
        X * b.size δ B I I' ∧
    S.chance.tree.moment (b.order p) (fun ξ => norm 4 (Schatten.stack K fun k =>
      raise Report.final (P.coeff I') χ Report.table k (held (live act) P.H k ξ))) ≤
        X * b.size δ B I I' := by
  have hq := zero_le_one.trans (b.lower h.hp)
  constructor
  · refine (moment_le hq (fun _ => Schatten.norm_nonneg _ _) ?_).trans (b.of_two (h.heat I I'))
    intro ξ
    refine (hc.stack (fun k => held (live act) P.H k ξ)).trans_eq ?_
    rw [h.stop.stack_eq]
    rfl
  · refine (moment_le hq (fun _ => Schatten.norm_nonneg _ _) ?_).trans
      (b.of_two (h.heat I' I).swap)
    intro ξ
    refine (hc.stack' (fun k => held (live act) P.H k ξ)).trans_eq ?_
    rw [h.stop.stack_eq]
    rfl

end Controlled
end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end

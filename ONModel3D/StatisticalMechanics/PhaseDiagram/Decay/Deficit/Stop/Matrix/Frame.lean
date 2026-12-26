module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Column

/-! The common rough bound of a cross block, with one or both marks strong. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Schatten (cross)

/-- Each rectangular moment is available in a positive multiple of four. -/
def Fitted (p : ℝ) : Prop := ∀ b : Mode, ∃ r : ℕ, 1 ≤ r ∧ b.order p = 4*r

theorem fitted {r : ℕ} (hr : 1 ≤ r) : Fitted (8*r) := by
  intro b
  cases b
  · exact ⟨2*r,by omega,by simp only [Mode.order]; push_cast; ring⟩
  · exact ⟨2*r,by omega,by simp only [Mode.order]; push_cast; ring⟩
  · exact ⟨r,hr,by rw [Mode.order]; ring⟩

def rectangle (P : Board μ s w R K J) (act : ℕ → Record K → Prop) (I I' : Mark R)
    (ξ : Record K) : ℕ → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ :=
  cross Report.final (P.coeff I) (P.coeff I') Report.table (fun k => halted act P.G k ξ)

/-- In addition to the terminal norm, the rectangular estimates use squares
dominated by one positive matrix along the entire path. -/
def Frame (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (p δ B C : ℝ) (b : Mode) : Prop :=
  ∀ I I', ∃ f : Record K → ℝ, (∀ ξ, 0 ≤ f ξ) ∧
    (∀ ξ, Rough K (P.rectangle act I I' ξ) (f ξ)) ∧
    S.chance.tree.moment (b.order p) f ≤ C * b.size δ B I I'

theorem frame {p : ℝ} (hp : Fitted p) (b : Mode) (a C D : ℝ) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    ∃ Z > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {δ B : ℝ}, P.Budget S act p δ B a C D → P.Frame S act p δ B Z b := by
  obtain ⟨r,hr,he⟩ := hp b
  obtain ⟨Z,hZ,h⟩ := Schatten.frame_bound r hr (by norm_num : (0:ℝ) < 1/4)
  have hl : 0 ≤ lastCost a C D := by unfold lastCost; positivity
  refine ⟨Z*(3*3 + 3 + 3 + D + lastCost a C D * lastCost a C D),by positivity,
    fun {Ω} _ {μ s w K J R P S act δ B} hb I I' => ?_⟩
  obtain ⟨f,hf,hf'⟩ := hb.drift I I'
  obtain ⟨X,hX,h₁,h₂⟩ := h _ S.chance.tree S.chance.tree_regular K S.chance.noise
    S.chance.is_noise act hb.stop.known_act _ _ Report.final (P.coeff I) (P.coeff I')
    Report.table P.G P.H (P.F S) P.loss P.kernel P.loss_kernel P.known_H P.H_symm
      (P.step S) f hf.nonneg hf'
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_two hb.hp
  have h₃ := Mode.of_two ((hb.init I).mul hp' (by norm_num) (by norm_num) (hb.init I')) b
  have h₄ := Mode.of_two (hb.heat I I') b
  have h₅ := Mode.of_two (hb.heat I' I).swap b
  have h₆ := Mode.of_two hf b
  have h₇ := Mode.of_two ((hb.loss I).mul hp' hl hl (hb.loss I')) b
  simp only [← he,hb.stop.stack_eq,hb.stop.waste_eq] at h₂
  refine ⟨X,hX,h₁,h₂.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add h₃ h₄) h₅) h₆) h₇) hZ.le).trans_eq (by ring)

variable {p δ B C : ℝ} {b : Mode}

theorem Frame.final_norm (h : P.Frame S act p δ B C b) (hp : 2 ≤ p) (I I' : Mark R) :
    S.chance.tree.moment (b.order p) (fun ξ => norm 4 (P.rectangle act I I' ξ K)) ≤
      C * b.size δ B I I' := by
  obtain ⟨X,hX,h₁,h₂⟩ := h I I'
  exact (moment_le (zero_le_one.trans (b.lower hp)) (fun _ => Schatten.norm_nonneg _ _)
    (fun ξ => (h₁ ξ).norm_le (hX ξ) le_rfl)).trans h₂

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end

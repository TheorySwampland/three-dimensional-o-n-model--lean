module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Visible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the order of the small rates before asking for the physical cutoff. The initial time can depend on all of these choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}
variable {ρ γ σ c q : ℝ} {p : Field κ}

def Secured (l : Filter ℕ) (T : ℕ → ℕ) (Y : ℕ → X → X → Field κ)
    (F : Flow.Frame κ) (k : ℕ) : Prop :=
  ∃ ρ γ σ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ γ ∧ 0 < σ ∧
  ∀ a ε : ℝ, 0 < a → 0 < ε →
    ∃ K ≥ 1, Available l T Y F K k a ρ γ σ ε

theorem outcome (h : Secured l T Y F k)
    (h₀ : ∀ K ≥ 1, Started l T Y F K k) :
    (∀ ε > (0:ℝ), ∀ᶠ z in late l T, ∀ i : ℕ, 4*i ≤ z.2 →
      ∀ b x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |Y z.1 x y z.2 i b k| ≤ exp (ε*z.2)) ∧
    ∃ δ > (0:ℝ), ∀ᶠ z in late l T, ∀ i : ℕ, 4*i+1 ≤ z.2 →
      ∀ b x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      |Y z.1 x y (z.2-1) i b k - Y z.1 x y z.2 i b k| ≤ exp (-δ*z.2) := by
  obtain ⟨ρ,γ,σ,hρ,hρ',hγ,hσ,hp⟩ := h
  constructor
  · intro ε hε
    obtain ⟨a,ha,he⟩ := choose k hε
    obtain ⟨K,hK,hv⟩ := hp a ε ha hε
    exact (hv.holding (h₀ K hK) ha).report he
  obtain ⟨c,q,hq⟩ := rate hρ hρ' hγ hσ (span_pos F)
  have hc := hq.positive
  have hε : 0 < c/4 := by positivity
  obtain ⟨a,ha,he⟩ := choose k hε
  obtain ⟨K,hK,hv⟩ := hp a (c/4) ha hε
  exact ⟨discount c,discount_pos hc,
    hv.visible (hv.holding (h₀ K hK) ha) ha hq hε.le (by linarith) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end

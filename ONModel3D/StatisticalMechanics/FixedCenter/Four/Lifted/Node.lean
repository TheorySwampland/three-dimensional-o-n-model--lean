module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Path

/-! The absolute leaf phase at a given node is the central phase times
the product of increments up to that node. Single-time tests thus lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

def node (j : Fin m) (r : History N V E m) : Profile N V E :=
  (r.1, fun i => r.2 i j)

def phase (j : Fin m) (θ : Frame V E m → Circle) : Table V E → Circle
  | (l,.inl i) => θ (l,.inl (.inl i))
  | (l,.inr (.inl e)) => θ (l,.inl (.inr e))
  | (l,.inr (.inr i)) => Polar.phase (fun k => θ (l,.inr (i,k))) j * θ (l,.inl (.inr i.1))

theorem positive_node (j : Fin m) {r : History N V E m} (hr : Supported r) :
    Positive (node j r) := ⟨hr.1, fun i => hr.2 i j⟩

theorem phase_one (j : Fin m) :
    phase j (1 : Frame V E m → Circle) = 1 := by
  funext x
  rcases x with ⟨l, i | e | i⟩ <;> simp [phase, Polar.phase]

variable (G : Graph N V E)

theorem evaluate_film (j : Fin m) (r : History N V E m) (θ : Frame V E m → Circle) :
    Convert.evaluate j (G.film r θ) = G.shot (node j r) (phase j θ) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Convert.evaluate, Graph.film, Graph.shot, phase, node, Polar.points, mul_div_cancel_right]

theorem test_node (j : Fin m)
    {F : Scene N V E → ℂ} (hf : ∀ p, Positive p → ∀ θ, F (G.shot p θ) = F (G.shot p 1))
    (r : History N V E m) (hr : Supported r) (θ : Frame V E m → Circle) :
    F (Convert.evaluate j (G.film r θ)) = F (Convert.evaluate j (G.film r 1)) := by
  rw [evaluate_film, evaluate_film, phase_one]
  exact hf _ (positive_node j hr) _

variable [Fintype V] [Fintype E] (t : E → ℝ)

theorem atNode (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost t (G.path Δ ω)) (G.law m Δ)) (j : Fin m)
    {F : Scene N V E → ℂ} (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B)
    (hf : ∀ p, Positive p → ∀ θ, F (G.shot p θ) = F (G.shot p 1)) :
    (∫ ω, (G.ratio Δ t (G.path Δ ω) : ℂ) * F (Convert.evaluate j (G.path Δ ω)) ∂G.law m Δ) =
      ∫ ω, G.boost t (G.path Δ ω) * F (Convert.evaluate j (G.path Δ ω)) ∂G.law m Δ :=
  (path G t hΔ hi (hF.comp (Convert.continuous_evaluate j).measurable)
    (fun _ => hB _) (test_node G j hf)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end

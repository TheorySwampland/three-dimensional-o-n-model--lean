module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Telescope

/-! Pulling a smooth limit back to repeated coordinates with moving
lattice offsets. In particular this controls derivatives in the common
center of two nearby magnetic endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open Fixed.Gap.Compact (analytic_derivatives derivatives_sum)

variable {m n : ℕ} {a : ℕ → Spacing} {x : Config 2 n}
    {H : Config 2 m → ℝ} {F : ℕ → (Fin m → Site) → ℝ}

variable {s : Fin m → Fin n} {z : Config 2 m} {o : ℕ → Fin m → Site}

theorem select_shift (s : Fin m → Fin n) (u : Fin n → Site) (d : Fin m → Site)
    (p : Fin n × Fin 3) :
    (u + single p) ∘ s + d = u ∘ s + d + increment (fiber s p.1) p.2 := by
  rw [← increment_fiber, add_right_comm]
  rfl

theorem pull (ha : Vanishing a) (s : Fin m → Fin n) (z : Config 2 m)
    (x : Config 2 n) (I : List (Fin n × Fin 3)) : Pull a x s z I := by
  induction I using List.reverseRecOn with
  | nil =>
    intro F H o h ho u hu
    exact h.limit [] _ (position_select ho hu s)
  | append_singleton I p ih =>
    intro F H o h ho u hu
    have he : (fun w : Config 2 n =>
        fderiv ℝ (fun v => H (v ∘ s + z)) w (single p)) =ᶠ[𝓝 x]
        (fun w => fderiv ℝ H (w ∘ s + z) (increment (fiber s p.1) p.2)) :=
      ((select_analytic s z x).continuousAt.eventually h.analytic.eventually_analyticAt).mono
        fun w hw => select_deriv s z w hw p
    simp only [differences_snoc, derivatives_snoc, select_shift, derivatives_congr he I]
    exact telescope ha h ho ih (fiber s p.1) p.2 u hu

theorem Matched.pullback (h : Matched a F H (x ∘ s + z)) (ha : Vanishing a)
    (ho : Tendsto (fun j => position (a j) ∘ o j) atTop (𝓝 z)) :
    Matched a (fun j v => F j (v ∘ s + o j)) (fun w => H (w ∘ s + z)) x :=
  ⟨h.analytic.comp (f := fun w : Config 2 n => w ∘ s + z)
    (select_analytic s z x), fun I => pull ha s z x I h ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Family

/-! Moving signals, outputs and velocities in a finite Gaussian table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

variable {U I : Type} [TopologicalSpace U] [Fintype I] {F : U → Ω → ℝ}
    {S : U → I × Fin 2 → Ω → ℝ} {V : U → I → Axis → Fin 2 → Ω → ℝ}
    {y : U → I × Fin 2 → ℝ}

namespace Family

omit [Fintype I] in
theorem score_family (hS : ∀ u, Family ν (fun t => S t u))
    (hV : ∀ i b j, Family ν (fun t => V t i b j))
    (hy : ∀ u, Continuous fun t => y t u) (i : I) (b : Axis) :
    Family ν (fun t => score (S t) (V t) (y t) i b) := by
  have he (j : Fin 2) := ((scalar ν (hy (i,j))).sub (hS (i,j))).mul (hV i b j)
  change Family ν (fun t ω => score (S t) (V t) (y t) i b ω)
  simp only [score, Fin.sum_univ_two]
  exact (he 0).add (he 1)

theorem likelihood_family (hS : ∀ u, Family ν (fun t => S t u))
    (hy : ∀ u, Continuous fun t => y t u) :
    Family ν (fun t => likelihood (S t) (y t)) := by
  refine ⟨fun t => measurable_likelihood (fun u => (hS u).measurable t) _, ?_,
    fun _ => ⟨_, Window.const ν 1, .of_forall fun t ω => ?_⟩⟩
  · intro ω
    unfold likelihood
    exact ((continuous_finsetSum _ (fun u _ =>
      ((hy u).sub ((hS u).continuous ω)).pow 2)).neg.div_const _).rexp
  rw [abs_of_pos (likelihood_pos _ _ _)]
  exact likelihood_le_one _ _ _

variable [FirstCountableTopology U]

theorem continuous_posterior (hS : ∀ u, Family ν (fun t => S t u))
    (hy : ∀ u, Continuous fun t => y t u) (hF : Family ν F) :
    Continuous (fun t => posterior ν (S t) (y t) (F t)) := by
  have hl := likelihood_family hS hy
  exact (hF.mul hl).mean.div hl.mean fun t =>
    (evidence_pos ν (fun u => (hS u).measurable t) _).ne'

/-- Joint continuity allows a changing true window and a changing output.
The unconditioned input law is held fixed. -/
theorem continuous_mixed (hS : ∀ u, Family ν (fun t => S t u))
    (hV : ∀ i b j, Family ν (fun t => V t i b j))
    (hy : ∀ u, Continuous fun t => y t u) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      Continuous fun t => mixed ν (S t) (V t) (y t) n i b := by
  have h := score_family hS hV hy
  have h₁ (i : I) (a : Axis) := continuous_posterior hS hy (h i a)
  have h₂ (i j : I) (a b : Axis) := continuous_posterior hS hy ((h i a).mul (h j b))
  have h₃ (i j k : I) (a b c : Axis) :=
    continuous_posterior hS hy (((h i a).mul (h j b)).mul (h k c))
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · exact continuous_const
  · exact continuous_const
  · exact (h₂ (i 0) (i 1) (b 0) (b 1)).sub
      ((h₁ (i 0) (b 0)).mul (h₁ (i 1) (b 1)))
  · have hx := h₁ (i 0) (b 0)
    have hy' := h₁ (i 1) (b 1)
    have hz := h₁ (i 2) (b 2)
    exact ((((h₃ (i 0) (i 1) (i 2) (b 0) (b 1) (b 2)).sub
      ((h₂ (i 0) (i 1) (b 0) (b 1)).mul hz)).sub
      ((h₂ (i 0) (i 2) (b 0) (b 2)).mul hy')).sub
      ((h₂ (i 1) (i 2) (b 1) (b 2)).mul hx)).add
      (((continuous_const.mul hx).mul hy').mul hz)
  · exact continuous_const

end Family

theorem continuous_mixed {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    (hS : ∀ u, Window ν (S u)) (hV : ∀ i b j, Window ν (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Continuous fun y => mixed ν S V y n i b :=
  Family.continuous_mixed (S := fun _ => S) (V := fun _ => V) (y := id)
    (fun u => .fixed (hS u)) (fun k a j => .fixed (hV k a j)) continuous_apply n i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end

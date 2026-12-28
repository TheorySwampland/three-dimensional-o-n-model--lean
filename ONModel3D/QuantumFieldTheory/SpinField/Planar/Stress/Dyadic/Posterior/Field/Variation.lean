module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Derivative

/-! Dominated differentiation of a report with an unbounded hidden variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

theorem Family.derivative {F G : ℝ → Ω → ℝ} (hf : Family ν F) (hg : Family ν G)
    (hd : ∀ t ω, HasDerivAt (fun r => F r ω) (G t ω) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ ω, F r ω ∂ν.toMeasure) (∫ ω, G t ω ∂ν.toMeasure) t := by
  obtain ⟨A, ha, he⟩ := hg.envelope t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (s := {r | ∀ ω, |G r ω| ≤ A ω}) (bound := A) he
    (.of_forall fun r => (hf.measurable r).aestronglyMeasurable)
    (hf.integrable t) (hg.measurable t).aestronglyMeasurable
    (.of_forall fun ω r hr => ?_) ha.integrable (.of_forall fun ω r _ => hd r ω)).2
  rw [Real.norm_eq_abs]
  exact hr ω

variable {I : Type} [TopologicalSpace Ω]

namespace Motion

/-- Local envelopes need only be integrable to every finite order
under the given prior, and can depend on the window and direction. -/
structure Regular (ν : ProbabilityMeasure Ω) (P : Motion I Ω) : Prop where
  delta : ∀ i b j, Family ν (P.delta i b j)
  rate : ∀ i b j, Family ν (P.rate i b j)

namespace Regular

variable {P : Motion I Ω} {S : I × Fin 2 → Ω → ℝ}

theorem affine {V : I → Axis → Fin 2 → Ω → ℝ} (hV : ∀ i b j, Continuous (V i b j))
    (hv : ∀ i b j, Window ν (V i b j)) : Regular ν (Motion.affine V hV) where
  delta i b j := (Family.scalar ν (continuous_id (X := ℝ))).mul (Family.fixed (hv i b j))
  rate i b j := Family.fixed (hv i b j)

theorem move_family (h : Regular ν P) (hS : ∀ k, Window ν (S k)) (i : I) (b : Axis)
    (k : I × Fin 2) : Family ν (fun t => P.move S i b t k) := by
  change Family ν (fun t ω => P.move S i b t k ω)
  by_cases he : k.1 = i
  · simp only [move, ite_eq_left he]
    exact (Family.fixed (hS k)).add (h.delta i b k.2)
  simp only [move, ite_eq_right he, add_zero]
  exact Family.fixed (hS k)

theorem moved (h : Regular ν P) (hS : ∀ k, Window ν (S k)) (i : I) (b : Axis)
    (t : ℝ) (k : I × Fin 2) : Window ν (P.move S i b t k) :=
  (h.move_family hS i b k).at_point t

theorem slope_family (h : Regular ν P) (hS : ∀ k, Window ν (S k))
    (y : I × Fin 2 → ℝ) (i : I) (b : Axis) : Family ν (P.slope S y i b) :=
  Family.score_family (S := P.move S i b) (V := fun t k a j => P.rate k a j t)
    (y := fun _ => y) (h.move_family hS i b) h.rate (fun _ => continuous_const) i b

theorem score_window (h : Regular ν P) (hS : ∀ k, Window ν (S k))
    (y : I × Fin 2 → ℝ) (i : I) (b : Axis) : Window ν (score S P.velocity y i b) := by
  rw [← slope_zero]
  exact (h.slope_family hS y i b).at_point 0

variable [Fintype I] {X : Ω → ℝ}

theorem weighted_derivative (h : Regular ν P) (hS : ∀ k, Window ν (S k))
    (y : I × Fin 2 → ℝ) (hX : Window ν X) (i : I) (b : Axis) :
    HasDerivAt (fun t => ∫ ω, X ω * likelihood (P.move S i b t) y ω ∂ν.toMeasure)
      (∫ ω, (X * score S P.velocity y i b) ω * likelihood S y ω ∂ν.toMeasure) 0 := by
  have hl := Family.likelihood_family (S := P.move S i b) (y := fun _ => y)
    (h.move_family hS i b) (fun _ => continuous_const)
  have hs := h.slope_family hS y i b
  have hx : Family ν (fun _ : ℝ => X) := Family.fixed hX
  have hd := (hx.mul hl).derivative (hx.mul (hs.mul hl))
    (fun t ω => (P.likelihood_derivative S y i b t ω).const_mul (X ω)) 0
  simpa only [slope_zero, move_zero, Pi.mul_apply, mul_assoc] using hd

theorem evidence_derivative (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) :
    HasDerivAt (fun t => ∫ ω, likelihood (P.move S i b t) y ω ∂ν.toMeasure)
      (∫ ω, score S P.velocity y i b ω * likelihood S y ω ∂ν.toMeasure) 0 := by
  simpa only [Pi.mul_apply, one_mul] using hr.weighted_derivative hS y
    (Window.const ν 1) i b

theorem posterior_derivative (hr : Regular ν P) (hS : ∀ k, Window ν (S k)) (y : I × Fin 2 → ℝ)
    (hX : Window ν X) (i : I) (b : Axis) :
    HasDerivAt (fun t => posterior ν (P.move S i b t) y X)
      (posterior ν S y (X * score S P.velocity y i b) -
        posterior ν S y X * posterior ν S y (score S P.velocity y i b)) 0 := by
  have hz := (evidence_pos ν (fun k => (hS k).measurable) y).ne'
  have h := (hr.weighted_derivative hS y hX i b).div (hr.evidence_derivative hS y i b)
    (by rw [move_zero]; exact hz)
  simp only [move_zero] at h
  unfold posterior
  convert h using 1
  field_simp

end Regular
end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Estimate

/-! Computing scores after taking the joint law of the field readings.
The score and likelihood depend only on these coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

variable {Ω E I : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
    {ν : ProbabilityMeasure Ω} {ρ : ProbabilityMeasure E} {w : Ω → E}

theorem integral_of_preserving (hw : MeasurePreserving w ν.toMeasure ρ.toMeasure)
    {F : E → ℝ} (hf : Measurable F) :
    (∫ x, F x ∂ρ.toMeasure) = ∫ x, F (w x) ∂ν.toMeasure := by
  rw [← hw.map_eq]
  exact integral_map hw.measurable.aemeasurable hf.aestronglyMeasurable

theorem controlled_of_preserving (hw : MeasurePreserving w ν.toMeasure ρ.toMeasure)
    {F : E → ℝ} (hf : Measurable F) {c B : ℝ} (hc : Controlled ν c B (F ∘ w)) :
    Controlled ρ c B F := by
  have hs : Measurable (fun x => F x ^ 2) := hf.pow_const _
  have he : Measurable (fun x => Real.exp (c * F x ^ 2)) := (measurable_const.mul hs).exp
  refine ⟨hf,?_,?_,?_,?_⟩
  · rw [← hw.map_eq]
    exact (integrable_map_measure hs.aestronglyMeasurable hw.measurable.aemeasurable).mpr
      hc.integrable_sq
  · exact (integral_of_preserving hw hs).le.trans hc.sq
  · rw [← hw.map_eq]
    exact (integrable_map_measure he.aestronglyMeasurable hw.measurable.aemeasurable).mpr
      hc.integrable_exp
  · exact (integral_of_preserving hw he).le.trans hc.exp

structure Match (ν : ProbabilityMeasure Ω) (ρ : ProbabilityMeasure E)
    (w : Ω → E) (S : I × Fin 2 → Ω → ℝ) (V : I → Axis → Fin 2 → Ω → ℝ)
    (T : I × Fin 2 → E → ℝ) (U : I → Axis → Fin 2 → E → ℝ) : Prop where
  preserving : MeasurePreserving w ν.toMeasure ρ.toMeasure
  signal : ∀ k, Measurable (T k)
  velocity : ∀ i b j, Measurable (U i b j)
  match_signal : ∀ k x, T k (w x) = S k x
  match_velocity : ∀ i b j x, U i b j (w x) = V i b j x

namespace Match

variable {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    {T : I × Fin 2 → E → ℝ} {U : I → Axis → Fin 2 → E → ℝ}
    (h : Match ν ρ w S V T U) (y : I × Fin 2 → ℝ)
include h

theorem posterior_eq {X : Ω → ℝ} {Y : E → ℝ} (hm : Measurable Y)
    (he : ∀ x, Y (w x) = X x) :
    posterior ρ T y Y = posterior ν S y X := by
  have hl := measurable_likelihood h.signal y
  have he' (x) : likelihood T y (w x) = likelihood S y x := by
    simp only [likelihood,h.match_signal]
  unfold posterior
  rw [integral_of_preserving h.preserving (F := fun x => Y x * likelihood T y x) (hm.mul hl),
    integral_of_preserving h.preserving hl]
  simp only [he,he']

theorem mixed_eq : ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
    mixed ρ T U y n i b = mixed ν S V y n i b := by
  let q := score T U y
  let p := score S V y
  have hm (i b) : Measurable (q i b) :=
    Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.sub (h.signal (i,j))).mul (h.velocity i b j)
  have he (i b x) : q i b (w x) = p i b x := by
    simp only [p,q,score,h.match_signal,h.match_velocity]
  have h₁ (i b) := h.posterior_eq y (hm i b) (he i b)
  have h₂ (i j b d) : posterior ρ T y (q i b * q j d) = posterior ν S y (p i b * p j d) :=
    h.posterior_eq y ((hm i b).mul (hm j d)) fun x => congrArg₂ (· * ·) (he i b x) (he j d x)
  have h₃ (i j k b d e) : posterior ρ T y (q i b * q j d * q k e) =
      posterior ν S y (p i b * p j d * p k e) :=
    h.posterior_eq y (((hm i b).mul (hm j d)).mul (hm k e)) fun x =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (he i b x) (he j d x)) (he k e x)
  dsimp only [p,q] at h₁ h₂ h₃
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · rfl
  · rfl
  · simp only [mixed,h₁,h₂]
  · simp only [mixed,h₁,h₂,h₃]
  · rfl

theorem mean_eq (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (x : Ω) :
    meanMixed ρ T U n i b (fun k => T k (w x)) =
      meanMixed ν S V n i b (fun k => S k x) := by
  simp only [meanMixed,h.match_signal,h.mixed_eq]

end Match

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end

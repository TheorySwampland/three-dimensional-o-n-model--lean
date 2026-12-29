module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier

/-! Restriction to a measurable set is a self-adjoint L² multiplier.
Composition of restrictions is restriction to the intersection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

omit [MeasurableSpace X] in
private theorem indicator_bound (s : Set X) : ∃ K : ℝ, ∀ ω, ‖s.indicator (fun _ => (1 : ℂ)) ω‖ ≤ K :=
  ⟨1, fun ω => by
    by_cases h : ω ∈ s <;> simp [h]⟩

def cut (s : Set X) (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  multiplier μ (s.indicator (fun _ => 1)) (measurable_const.indicator hs) (indicator_bound s)

theorem cut_ae (s : Set X) (hs : MeasurableSet s) (x : Lp ℂ 2 μ) :
    ⇑(cut μ s hs x) =ᵐ[μ] s.indicator (⇑x) := by
  refine (multiplier_ae μ _ _ (indicator_bound s) x).trans ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  by_cases h : ω ∈ s <;> simp [h]

private theorem multiplier_eq {f g : X → ℂ} {hf : Measurable f} {hg : Measurable g}
    {hb : ∃ K : ℝ, ∀ ω, ‖f ω‖ ≤ K} {hc : ∃ K : ℝ, ∀ ω, ‖g ω‖ ≤ K} (h : f = g) :
    multiplier μ f hf hb = multiplier μ g hg hc := by
  subst g
  rfl

theorem cut_adjoint (s : Set X) (hs : MeasurableSet s) : (cut μ s hs).adjoint = cut μ s hs := by
  unfold cut
  rw [multiplier_adjoint]
  apply multiplier_eq
  funext ω
  by_cases h : ω ∈ s <;> simp [h]

theorem cut_mul (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cut μ s hs * cut μ t ht = cut μ (s ∩ t) (hs.inter ht) := by
  unfold cut
  rw [multiplier_mul]
  apply multiplier_eq
  funext ω
  by_cases h : ω ∈ s <;> by_cases h' : ω ∈ t <;> simp [h, h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end

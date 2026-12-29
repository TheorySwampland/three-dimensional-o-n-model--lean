module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Result

/-! A single sequence of microscopic Gaussian reports gives
all changes of length unit. Its forecast at physical radius
one eighth suffices for reflected magnetic approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {D η c C : ℝ} (d : Design)

theorem admissible (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hK : K ⊆ family S)
    (F : ∀ Q, Q ∈ K → Entries) (hD : 0 < D)
    (hl : ∀ Q hQ, d.Limit S Q (F Q hQ))
    (hp : ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z Q → d.Price b a D) :
    ∃ f : Rule S K D, f.tensor = F ∧ f.table = d.table ∧ f.Common ∧ f.Visible := by
  let f : Rule S K D := ⟨F,d.table,hD,fun Q hQ b a z h =>
    d.samples (hl Q hQ) h (hp Q hQ b a z h)⟩
  refine ⟨f,rfl,rfl,?_,f.visible hS hg hη hc hC ?_⟩
  · intro Q hQ r hr hR hx
    obtain ⟨b,a,z,h⟩ := hK hQ
    have hy : Realization S b (zoomMesh r hr ∘ a) (fun k => zoomUnit (z k) hx)
        (action (Real.log r) Q) := by
      rw [action,flow,Real.exp_log hr]
      exact h.dilate hS hg hη hc hr hx
    exact ⟨b,a,z,d.cells b a,h,d.unscaled (hl Q hQ) h,d.reads (hl _ hR) hr hy⟩
  intro Q b a z h i j
  exact ⟨D,(d.forecast z (hp Q Q.property b a z h)).mono fun _ hk => (hk i j).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

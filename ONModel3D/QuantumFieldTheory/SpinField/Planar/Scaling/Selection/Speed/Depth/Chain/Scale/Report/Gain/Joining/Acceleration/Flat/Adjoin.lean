module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Adjoin

/-! Adding the higher support sector requires no control
of the chosen linear extension on that sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {P : AddSubgroup E} {Q : AddSubgroup U}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Enlarges (P : AddSubgroup E) (Z : AddSubgroup (E × V)) : Prop where
  project : ∀ x ∈ Z, x.1 ∈ P
  inject : ∀ x ∈ P, (x,0) ∈ Z

theorem Sustains.adjoin (h : Sustains d P Q) {Z : AddSubgroup (E × V)}
    (he : Enlarges P Z) (T : ℕ → V →L[ℝ] E × V) :
    Sustains (d.adjoin T) Z Q := by
  refine ⟨fun j x hx => h.read j _ (he.project _ hx),
    fun j y hy => he.inject _ (h.insert j _ hy),?_,h.back,fun y hy => he.inject _ (h.menu _ hy)⟩
  intro j y hy
  change (d.A j (d.S j y),0) + T j 0 ∈ Z
  rw [map_zero,add_zero]
  exact he.inject _ (h.forward j y hy)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

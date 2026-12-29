module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition

/-! Replace one coordinate by a fresh sample from its conditional marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory

variable {ι C X : Type*} [DecidableEq ι]

def redraw (i : ι) (z : C × (ι → X)) (x : X) : C × (ι → X) :=
  (z.1, Function.update z.2 i x)

variable [MeasurableSpace C] [MeasurableSpace X]

theorem measurable_redraw (i : ι) :
    Measurable (fun w : (C × (ι → X)) × X => redraw i w.1 w.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_update' (X := fun _ : ι => X) (a := i)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

namespace Chart

variable (q : Chart ι C X) (i : ι) (π : Measure (C × (ι → X)))

def refresh : Measure (C × (ι → X)) :=
  (π.compProd ((q.slot i).prodMkRight (ι → X))).map (fun w => redraw i w.1 w.2)

variable {S : Set (C × (ι → X))}

theorem measurable_refresh_slice (hS : MeasurableSet S) :
    Measurable (fun z : C × (ι → X) => q.slot i z.1 {x | redraw i z x ∈ S}) :=
  Kernel.measurable_kernel_prodMk_left (κ := (q.slot i).prodMkRight (ι → X))
    (hS.preimage (measurable_redraw i))

theorem refresh_apply [SFinite π] (hS : MeasurableSet S) :
    q.refresh i π S = ∫⁻ z, q.slot i z.1 {x | redraw i z x ∈ S} ∂π := by
  rw [refresh, Measure.map_apply (measurable_redraw i) hS,
    Measure.compProd_apply (hS.preimage (measurable_redraw i))]
  rfl

theorem refresh_null [SFinite π] (hS : MeasurableSet S) :
    q.refresh i π S = 0 ↔ ∀ᵐ z ∂π, q.slot i z.1 {x | redraw i z x ∈ S} = 0 := by
  rw [q.refresh_apply i π hS, lintegral_eq_zero_iff (q.measurable_refresh_slice i hS)]
  rfl

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end

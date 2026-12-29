module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refresh

/-! An event that ignores a hole retains this property upon
refreshing any of the other conditional coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {ι C X : Type*} [DecidableEq ι]


def Omit (j : ι) (S : Set (C × (ι → X))) : Prop :=
  ∀ z x, redraw j z x ∈ S ↔ z ∈ S

def Uses (J : Finset ι) (S : Set (C × (ι → X))) : Prop :=
  ∀ c (x y : ι → X), (∀ i ∈ J, x i = y i) → ((c,x) ∈ S ↔ (c,y) ∈ S)

theorem Uses.omitted {J : Finset ι} {S : Set (C × (ι → X))}
    (h : Uses J S) {j : ι} (hj : j ∉ J) : Omit j S := by
  intro z x
  apply h
  intro i hi
  exact Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _

variable [MeasurableSpace C] [MeasurableSpace X]

namespace Chart

variable (q : Chart ι C X) (i : ι) (S : Set (C × (ι → X)))

/-- Base points with a positive-probability continuation into the event. -/
def extension : Set (C × (ι → X)) :=
  {z | q.slot i z.1 {x | redraw i z x ∈ S} ≠ 0}

theorem measurable_extension (hS : MeasurableSet S) : MeasurableSet (q.extension i S) :=
  (measurableSet_eq_fun (q.measurable_refresh_slice i hS) measurable_const).compl

theorem extension_null (π : Measure (C × (ι → X))) [SFinite π]
    (hS : MeasurableSet S) :
    π (q.extension i S) = 0 ↔ q.refresh i π S = 0 := by
  rw [q.refresh_null i π hS, ae_iff]
  rfl

theorem uses_extension {J : Finset ι} (h : Uses (insert i J) S) :
    Uses J (q.extension i S) := by
  intro c x y hxy
  have he : {w | redraw i (c, x) w ∈ S} = {w | redraw i (c, y) w ∈ S} := by
    ext w
    apply h
    intro k hk
    by_cases hi : k = i
    · subst k
      simp
    · simp only [Function.update_of_ne hi, hxy k ((Finset.mem_insert.mp hk).resolve_left hi)]
  change q.slot i c {w | redraw i (c, x) w ∈ S} ≠ 0 ↔
    q.slot i c {w | redraw i (c, y) w ∈ S} ≠ 0
  rw [he]

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end

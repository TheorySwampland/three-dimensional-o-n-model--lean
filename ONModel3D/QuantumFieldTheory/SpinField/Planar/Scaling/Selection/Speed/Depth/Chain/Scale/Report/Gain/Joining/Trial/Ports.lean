module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Wall

/-! Identify the two-level instance of the full-record annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset
open scoped Classical

variable {F C : Type} [Nonempty F] {V : Finset Site} {i : Site} {m n : ℕ} {E : ℝ}

def Ports.adjacent (S : Finset Site) : Ports (Trace.Pattern (F × C) V) where
  all j x y := ∀ h : j ∈ V, x ⟨j,h⟩ = y ⟨j,h⟩
  visible j x y := ∀ h : j ∈ V, (j ∈ S → (x ⟨j,h⟩).1 = (y ⟨j,h⟩).1) ∧
    (j ∉ S → (x ⟨j,h⟩).2 = (y ⟨j,h⟩).2)
  kept j x y := ∀ h : j ∈ V, Trace.shown S x ⟨j,h⟩ = Trace.shown S y ⟨j,h⟩

theorem Shield.Test.ports {I W S : Finset Site} {A Y Z : Type}
    {f : Trace.Pattern (F × C) V → Y} {a : Trace.Pattern (F × C) V → A} {g : Y → Z}
    (h : Shield.Test I W S f a g) : (Ports.adjacent S).Test I W f a g where
  center x y he := h.center x y fun j hj => he _ hj j.property
  visible x y he j hj hj' := h.visible x y he ⟨j,hj'⟩ hj
  short x y he hv := h.short x y (fun j hj => he _ hj j.property) fun j hj => hv _ hj j.property
  long x y he hv := h.long x y he fun j hj => hv _ hj j.property

theorem Shield.bound_of_deep [Fintype F] [Fintype C] {p : Trace.Pattern (F × C) V → ℝ}
    (h : ∀ S, Deep p (Ports.adjacent S) i m n E) :
    Shield.Bound p (Trace.window m i) (Trace.window n i) E :=
  fun S _ _ _ _ f a g ht => h S f a g ht.ports

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end

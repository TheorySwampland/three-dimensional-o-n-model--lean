module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Move

/-! The short-support convention requires a chosen point only for a nonempty support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

abbrev Anchor (m : ℕ) := ∀ i : Finset (Cell m), i.Nonempty → ↥i

def shrink (b : ℕ) {m : ℕ} (w : Finset (Object (Cell m))) :=
  ∃ t : Finset (Cell m), w = {.inl t} ∧ t.Nonempty ∧ 8*t.card ≤ b

theorem shrink_single : shrink b ({.inl i} : Finset (Object (Cell (n*b)))) ↔
    i.Nonempty ∧ 8*i.card ≤ b := by
  refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
  rintro ⟨j,h,hj⟩
  have hij := Sum.inl.inj (singleton_injective h)
  exact hij.symm ▸ hj

theorem shrink_size (h : shrink b u) : u.card = 1 := by
  obtain ⟨j,rfl,_⟩ := h
  exact card_singleton _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end

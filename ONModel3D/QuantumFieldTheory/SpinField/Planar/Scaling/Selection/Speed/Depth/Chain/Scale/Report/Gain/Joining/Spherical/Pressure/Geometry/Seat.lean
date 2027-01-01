module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Choice

/-! Short individual inputs move to the selected parent. A larger family keeps every occupied parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

variable (a : Anchor (n*b)) (hb : 0 < b)

def seat (u : Finset (Object (Cell (n*b)))) : Finset (Cell n) :=
  if h : shrink b u then
    {Cell.parent hb (a h.choose h.choose_spec.2.1).val}
  else output (Cell.parent hb) u

theorem seat_move (u : Finset (Object (Cell (n*b)))) : Move hb u (seat a hb u) := by
  unfold seat
  split
  next h =>
    exact Or.inr ⟨h.choose,_,h.choose_spec.1,(a _ h.choose_spec.2.1).property,
      h.choose_spec.2.2,rfl⟩
  exact Or.inl rfl

theorem seat_small (hi : i.Nonempty) (hs : 8*i.card ≤ b) :
    seat a hb {.inl i} = {Cell.parent hb (a i hi).val} := by
  have h := (shrink_single (i := i)).mpr ⟨hi,hs⟩
  have he := Sum.inl.inj (singleton_injective h.choose_spec.1)
  have aux (j : Finset (Cell (n*b))) (hj : j.Nonempty) (he : i = j) :
      (a j hj).val = (a i hi).val := by subst j; rfl
  rw [seat,dite_eq_left h,aux _ _ he]

theorem seat_large (hl : 1 < u.card) :
    seat a hb u = output (Cell.parent hb) u := by
  rw [seat,dite_eq_right (show ¬shrink b u from fun h => hl.ne (shrink_size h).symm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end

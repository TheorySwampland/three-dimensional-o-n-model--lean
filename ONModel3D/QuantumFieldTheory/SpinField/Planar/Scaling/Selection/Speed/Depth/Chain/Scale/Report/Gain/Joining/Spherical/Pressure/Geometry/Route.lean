module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Seat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Sum

/-! The unique registration on the physical grid eliminates the sum over alternative labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas Translation.Vacuum
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {hb : 0 < b}
    {u : Finset (Object (Cell (n*b)))} {i : Finset (Cell (n*b))}

variable (a : Anchor (n*b)) (hb : 0 < b)

def route (ha : 0 ≤ A) : Labels n b ha hb (Finset (Object (Cell (n*b)))) where
  domain := source n b A ha
  label := id
  site := seat a hb
  inside _ h := h
  move j _ := seat_move a hb j

private theorem identity_fiber {I : Type} {t : Finset I} {x : I} (h : x ∈ t) :
    fiber t id x = {x} := by
  ext i
  rw [fiber,mem_filter,mem_singleton,id_eq]
  exact ⟨fun u => u.2,fun e => ⟨e.symm ▸ h,e⟩⟩

theorem route_fiber (hu : u ∈ source n b A ha) :
    fiber (route a hb ha).domain (route a hb ha).label u = {u} := identity_fiber hu

theorem route_price {k : ℕ} {C D : ℝ} (h : Price n b ha hb k C D)
    (hu : u ∈ source n b A ha) :
    ∑ j ∈ fiber (route a hb ha).domain (route a hb ha).label u,
      exp ((C+2)*total j-j.card*D) * exp ((4*(k:ℝ)+2)*(seat a hb j).card) ≤
      exp ((∑ i ∈ u, Fusion.degree (rate k) i : ℕ):ℝ) := by
  refine h.allocate (route a hb ha) (fee := fun j => exp ((C+2)*total j-j.card*D))
    (fun _ _ => (Real.exp_pos _).le) hu ?_
  rw [route_fiber a hb hu,sum_singleton]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end

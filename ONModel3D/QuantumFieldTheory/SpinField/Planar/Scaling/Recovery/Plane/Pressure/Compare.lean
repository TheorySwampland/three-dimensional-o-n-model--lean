module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Lower.Outer

/-! Opening a whole block in the torus costs at most the free block increment plus a wall term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

open Stress.Fixed.Construction (cubeWall)

variable {p : Site →+ T} {n r : ℕ} {C : ℝ}

theorem split (c : T) (o : ↥(box n)) (hp : Set.InjOn p (↑(box n) : Set Site)) (A : Finset T) :
    (∫ z, exterior p c n A z *
      Tube.weight betaChi o (retained p c (box n) A) (z ∘ chart p c (box n))
      ∂XY.product T) = partition p A := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← inner_weight c o hp A z, exterior, graphWeight, graphWeight, graphWeight,
    ← Real.exp_add, ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul]
  by_cases h : e ∈ support p c (box n) <;> simp [innerBond,outerBond,h]

omit [Fintype T] in
private theorem local_marginal (c : T) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (4*r)) : Set Site))
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C)
    (z : ↥(box (4*r)) → Circle) :
    let m := fun B => marginal (region (box (4*r)) (cubeWall (4*r)))
      (Tube.weight betaChi (center r) (retained p c (box (4*r)) B)) z
    m (A ∪ patch p c r) ≤ Real.exp (2*C^2) * m A := by

  intro m
  refine Tube.marginal_upper_lattice (center r) ?_ (Finset.filter_subset _ _) ?_
    (wall_disjoint hr) h z
  · intro e he
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hb,Finset.mem_union_left _ ha⟩
  intro e he
  obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hn
  have hh := (Finset.mem_union.mp ha).resolve_left
    (fun ho => hm (Finset.mem_filter.mpr ⟨hb,ho⟩))
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hh
  have hq : x = e.1 :=
    hp (Angle.box_le_box (by omega : r ≤ 4*r) hx) (mem_internal.mp hb).1 (add_left_cancel hxe)
  rw [hq] at hx
  exact ⟨Angle.box_le_box (by omega : r ≤ r+1) hx, (neighbor hx e.2).1⟩


theorem ratio (c : T) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (4*r)) : Set Site))
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    let unit := fun B => total (center r) (retained p c (box (4*r)) B)
    let B := A ∪ patch p c r
    partition p B / unit B ≤ Real.exp (2*C^2) * (partition p A / unit A) := by
  let B := A ∪ patch p c r
  let M (D : Finset T) := Tube.weight betaChi (center r) (retained p c (box (4*r)) D)
  let F := exterior p c (4*r) A
  have hM (D) : Continuous (M D) := continuous_graphWeight _ _ _
  have hF : Continuous F := continuous_graphWeight _ _ _
  have hx : F = exterior p c (4*r) B := by
    unfold F exterior B
    rw [outer_eq p c r A hr]
  have ha := attach (chart_injective c hp) (outside_chart c hp) (hM B) (hM A)
    hF (fun _ => (Real.exp_pos _).le) (exterior_depends p c (by omega : 0 < 4*r) A)
    (local_marginal c A hr hp h)
  have hb : (∫ z, F z * M B (z ∘ chart p c (box (4*r))) ∂XY.product T) = partition p B := by
    rw [hx]
    exact split c (center r) hp B
  rw [hb] at ha
  unfold F M at ha
  rw [split c (center r) hp A] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end

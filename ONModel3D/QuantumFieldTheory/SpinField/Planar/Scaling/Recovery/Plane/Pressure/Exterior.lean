module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Weight

/-! Only boundary pins of the chart can be read by its exterior interactions. -/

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
open PhaseDiagram.Pressure (box_mem_iff)

def outside (p : Site →+ T) (c : T) (n : ℕ) := (patch p c (n-1))ᶜ

def exterior (p : Site →+ T) (c : T) (n : ℕ) (A : Finset T) :=
  graphWeight Prod.fst (tip p) (outerBond p c (box n) A)

variable {p : Site →+ T} {n : ℕ}

omit [Fintype T] in
private theorem slot_mem (c : T) {x : Site} (hx : x ∈ box n) (i : Fin 3)
    (hs : x + Pi.single i 1 ∈ box n) :
    (place p c x,i) ∈ support p c (box n) :=
  Finset.mem_image.mpr ⟨(x,i),mem_internal.mpr ⟨hx,hs⟩,rfl⟩

theorem neighbor {x : Site} {r : ℕ} (hx : x ∈ box r) (i : Fin 3) :
    x + Pi.single i 1 ∈ box (r+1) ∧ x - Pi.single i 1 ∈ box (r+1) := by
  constructor <;> refine (box_mem_iff _ _).mpr fun j => ?_ <;>
    have hh := (box_mem_iff x _).mp hx j
  all_goals
    by_cases hj : j = i <;> simp [hj] at * <;> omega


theorem cut_ends (p : Site →+ T) (c : T) (hn : 0 < n) {e : T × Fin 3}
    (he : e ∉ support p c (box n)) : e.1 ∈ outside p c n ∧ tip p e ∈ outside p c n := by
  have hn' : n-1+1 = n := Nat.sub_add_cancel hn
  obtain ⟨a,i⟩ := e
  constructor
  · refine Finset.mem_compl.mpr fun h => ?_
    obtain ⟨x,hx,ha⟩ := Finset.mem_image.mp h
    have hpos := (neighbor hx i).1
    rw [hn'] at hpos
    have hm := slot_mem (p := p) c (Angle.box_le_box (Nat.sub_le n 1) hx) i hpos
    change place p c x = a at ha
    rw [ha] at hm
    exact he hm
  · refine Finset.mem_compl.mpr fun h => ?_
    obtain ⟨x,hx,ha⟩ := Finset.mem_image.mp h
    have hneg := (neighbor hx i).2
    rw [hn'] at hneg
    have heq : place p c (x - Pi.single i 1) = a := by
      change c + p x = a + p (Pi.single i 1) at ha
      rw [place,map_sub,← add_sub_assoc,ha,add_sub_cancel_right]
    have hm := slot_mem (p := p) c hneg i
      (by rw [sub_add_cancel]; exact Angle.box_le_box (Nat.sub_le n 1) hx)
    rw [heq] at hm
    exact he hm


theorem outside_chart (c : T) (h : Set.InjOn p (↑(box n) : Set Site)) (x : ↥(box n)) :
    chart p c (box n) x ∈ outside p c n ↔ x ∈ region (box n) (cubeWall n) := by
  rw [outside,Finset.mem_compl,mem_region,cubeWall,Finset.mem_sdiff]
  constructor
  · intro hh
    exact ⟨x.property,fun hx => hh (Finset.mem_image.mpr ⟨x.val,hx,rfl⟩)⟩
  · rintro ⟨_,hx⟩ hy
    obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp hy
    have he := h (Angle.box_le_box (Nat.sub_le n 1) hz) x.property (add_left_cancel hz')
    exact hx (he ▸ hz)

theorem exterior_depends (p : Site →+ T) (c : T) (hn : 0 < n) (A : Finset T)
    (z w : T → Circle) (h : ∀ i ∈ outside p c n, z i = w i) :
    exterior p c n A z = exterior p c n A w := by
  unfold exterior graphWeight
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ support p c (box n)
  · simp only [outerBond,ite_eq_left he,zero_mul]
  obtain ⟨hf,ht⟩ := cut_ends p c hn he
  rw [h _ hf,h _ ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end

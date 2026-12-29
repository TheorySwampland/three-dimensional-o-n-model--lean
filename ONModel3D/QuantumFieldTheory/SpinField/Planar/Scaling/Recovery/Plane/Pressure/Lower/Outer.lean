module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open StatisticalMechanics PhaseDiagram
open XY.Current (mem_internal)
open Critical (mem_box_norm)

variable {T : Type} [AddCommGroup T] [DecidableEq T]

/-- Every bond starting in the inserted patch belongs to the larger chart. -/
theorem patch_support (p : Site →+ T) (c : T) (r : ℕ) (hr : 1 ≤ r)
    {e : T × Fin 3} (he : e.1 ∈ patch p c r) :
    e ∈ support p c (box (4*r)) := by
  obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp he
  have hnorm := mem_box_norm.mp hx
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrad : (r : ℝ) + 1 ≤ ((4*r : ℕ) : ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hr']
  have hstart : x ∈ box (4*r) := mem_box_norm.mpr (hnorm.trans (by linarith only [hrad]))
  have hend : target (x,e.2) ∈ box (4*r) := by
    apply mem_box_norm.mpr
    calc
      ‖target (x,e.2)‖ ≤ ‖x‖ + 1 := by
        change ‖x + Pi.single e.2 (1 : ℤ)‖ ≤ ‖x‖ + 1
        simpa only [Pi.norm_single,norm_one] using norm_add_le x (Pi.single e.2 (1 : ℤ))
      _ ≤ ((4*r : ℕ) : ℝ) := by linarith only [hnorm,hrad]
  exact Finset.mem_image.mpr ⟨(x,e.2),mem_internal.mpr ⟨hstart,hend⟩,Prod.ext heq rfl⟩

/-- Filling the patch leaves all exterior couplings unchanged. -/
theorem outer_eq (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r) :
    outerBond p c (box (4*r)) (A ∪ patch p c r) =
      outerBond p c (box (4*r)) A := by
  funext e
  by_cases hs : e ∈ support p c (box (4*r))
  · simp only [outerBond,ite_eq_left hs]
  have he : e.1 ∉ patch p c r := fun hm => hs (patch_support p c r hr hm)
  simp only [outerBond,ite_eq_right hs,bond,Finset.mem_union,he,or_false]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end

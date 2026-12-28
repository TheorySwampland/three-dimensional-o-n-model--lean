module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Degree

/-! Place the distinguished mark at the negative corner. Translation
then puts both ordinary endpoints in a common positive octant, with
room to translate the observation point throughout the near cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open NonGaussian Bridge
open Collision (State)
open Collision.Fusion.Estimate (H)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open QFTInfra.LatticeMaximalCorrelation (coord_le_dist_zero)
open Return (Active)

variable {ν : State} {R : ℕ} {u z : Site}

def anchor (R : ℕ) : Site := fun _ => -6 * (R:ℤ)

def region (R : ℕ) : Finset Site :=
  (box (9*R)).filter fun u => ∀ i, 3 * (R:ℤ) ≤ u i

def move (R : ℕ) (z u : Site) : Site := u - anchor R + z

theorem subset_box (R : ℕ) : region R ⊆ box (9*R) := Finset.filter_subset ..

theorem positive (hu : u ∈ region R) : 0 ≤ u ∧ (R:ℤ) ≤ u 0 := by
  have h := (Finset.mem_filter.mp hu).2
  exact ⟨fun i => by change 0 ≤ u i; have := h i; omega,by have := h 0; omega⟩

theorem subset_remote (R : ℕ) : region R ⊆ Geometry.remote R := fun _ hu =>
  Geometry.mem_remote.mpr ⟨subset_box _ hu,(Finset.mem_filter.mp hu).2 0⟩

theorem move_injective (R : ℕ) (z : Site) : Function.Injective (move R z) :=
  fun _ _ he => by
    unfold move at he
    simpa only [sub_add_cancel] using congrArg (fun w => w + anchor R) (add_right_cancel he)

theorem move_mem (hz : z ∈ box (R/2)) (hu : u ∈ box (5*R/2)) :
    move R z u ∈ region R := by
  have hh (i : Fin 3) : 3 * (R:ℤ) ≤ move R z u i ∧ move R z u i ≤ 9 * (R:ℤ) := by
    have := (box_mem_iff _ _).mp hu i
    have := (box_mem_iff _ _).mp hz i
    simp only [move,Pi.add_apply,Pi.sub_apply,anchor]
    omega
  refine Finset.mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun i => ?_,fun i => (hh i).1⟩
  have := hh i
  omega

theorem outside (hu : u ∈ box (5*R/2)) :
    (R:ℝ) ≤ dist (anchor R) u ∧ anchor R - u ∈ box (9*R) := by
  have hb := (box_mem_iff _ _).mp hu
  constructor
  · have he : (R:ℝ) ≤ ((u-anchor R) 0 : ℝ) := by
      rw [Pi.sub_apply,anchor,Int.cast_sub]
      exact_mod_cast (by have := hb 0; omega : (R:ℤ) ≤ u 0 - -6 * (R:ℤ))
    rw [dist_comm]
    simpa only [dist_eq_norm,sub_zero] using
      he.trans ((le_abs_self _).trans (coord_le_dist_zero (u-anchor R) 0))
  · refine (box_mem_iff _ _).mpr fun i => ?_
    have := hb i
    simp only [Pi.sub_apply,anchor]
    omega

theorem translate (hν : Active ν) (R : ℕ) (z u v : Site) :
    H ν (anchor R) u v = fourPoint ν (move R z u) (move R z v) z z := by
  rw [H,fourPoint_swap ν _ _ z z,Return.Label.center hν,Return.Label.center hν z,
    move,move,add_sub_cancel_right,add_sub_cancel_right]

theorem four_nonneg (hν : Active ν) (x y z : Site) : 0 ≤ fourPoint ν x y z z := by
  rw [fourPoint_swap]
  exact hν.H_nonneg z x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

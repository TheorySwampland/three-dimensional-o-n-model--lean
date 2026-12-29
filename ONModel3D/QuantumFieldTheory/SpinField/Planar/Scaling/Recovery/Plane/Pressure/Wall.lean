module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
import Mathlib.Tactic.Linarith

/-! The common boundary response constant also applies when the
source cube includes the nearest endpoints of its retained bonds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open Finset StatisticalMechanics
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate

theorem wall_disjoint {r : ℕ} (hr : 1 ≤ r) : Disjoint (box (r+1)) (cubeWall (4*r)) :=
  disjoint_left.mpr fun x hx hw => Angle.wall_disjoint_of_lt (by omega) x hw hx

/-- One critical cross-response constant works for the enlarged inner cube
at every positive integer radius. -/
theorem wall_uniform (ht : Current.BoundedTwist) :
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C := by
  obtain ⟨C,_,hlarge⟩ := Angle.uniformCross_ratio ht (a := 2) zero_le_two
  have hsmall (i : Fin 4) : ∃ K : ℝ, Angle.UniformCross (box (4*(i.val+1)))
      (box (i.val+1+1)) (cubeWall (4*(i.val+1))) K :=
    Angle.finite_response _ _ _ (wall_disjoint (by omega))
  choose K hK using hsmall
  let D : ℝ := univ.sup' (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) K
  refine ⟨max C D,?_⟩
  intro r hr
  by_cases h : 5 ≤ r
  · have hs : (5:ℝ) ≤ r := by exact_mod_cast h
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    apply Angle.UniformCross.mono _ (le_max_left C D)
    refine hlarge (r:ℝ) hs 0 _ _ _ ?_ ?_
    · intro x hx
      have hx' := Critical.mem_box_norm.mp hx
      push_cast at hx'
      simp only [sub_zero]
      linarith only [hx',hr']
    · intro x hx y hy
      have hx' := Critical.mem_box_norm.mp hx
      have hy' : ((4*r-1 : ℕ):ℝ) < ‖y‖ :=
        lt_of_not_ge fun hn => (mem_sdiff.mp hy).2 (Critical.mem_box_norm.mpr hn)
      rw [Nat.cast_sub (by omega : 1 ≤ 4*r)] at hy'
      push_cast at hx' hy'
      linarith only [hx',hy',norm_le_norm_sub_add y x,hr']
  · let i : Fin 4 := ⟨r-1,by omega⟩
    have hi : i.val+1 = r := by dsimp [i]; omega
    have hiK := hK i
    rw [hi] at hiK
    exact hiK.mono ((le_sup' K (mem_univ i) : K i ≤ D).trans (le_max_right C D))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

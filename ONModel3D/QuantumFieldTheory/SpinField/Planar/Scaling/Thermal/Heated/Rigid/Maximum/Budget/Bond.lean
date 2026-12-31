module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Window.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Row.Definition

/-! A uniform bond estimate in the original annulus applies at every point of the selected cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress
open Detect (Row)
open NonGaussian (betaChi)
open Truncate.IR (response)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {a b z : Site} {J n R i : ℕ} {s B N : ℝ}

theorem Shell.outside (h : Shell s n a b) (hs : 32 ≤ s) (hn : 0 < n)
    (hz : ∀ x ∈ box (J*R), z+x ∈ box (width s*n)) :
    a-z ∉ box (J*R) ∧ b-z ∉ box (J*R) := by
  have hp : 0 < s*n := mul_pos (by linarith only [hs]) (Nat.cast_pos.mpr hn)
  have leg (x : Site) (hx : 10*s*n ≤ ‖x‖) : x-z ∉ box (J*R) := by
    intro hx'
    have hu := mem_box_norm.mp (hz _ hx')
    rw [show z+(x-z) = x by abel] at hu
    linarith only [hp,hu,hx,(box_bounds hs n).1]
  exact ⟨leg a h.left.1,leg b h.right.1⟩

theorem Shell.bond_bound (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hμ : Row (coupling ν (u i)) (state ν (u i))) (hp : 0 < Unit.p ν (u i))
    (hshell : Shell s (u i) a b) (hs : 32 ≤ s)
    (hz : ∀ x ∈ box (J*R), z+x ∈ box (width s*u i))
    (hh : ∀ j : Fin 3, ∀ d : Heat.Kernel.Pair,
      Annulus 128 s (locate (reciprocal (u i) (h.pos i)) d) → |bond h i d j| ≤ B)
    (hN : 0 < N) (hb : B ≤ (J:ℝ)⁻¹ * N) :
    ∀ x ∈ box (J*R), ∀ j : Fin 3,
      |response (state ν (u i)) (a-z) (b-z) N (bondValue 2 (x,j))| ≤
        (J:ℝ)⁻¹ * Unit.p ν (u i) := by
  intro x hx j
  have ht := (hh j _ (hshell.annulus hs (h.pos i) (hz x hx))).trans hb
  rw [bond,abs_div,abs_of_pos hp,div_le_iff₀ hp] at ht
  rw [response,abs_div,abs_of_pos hN,div_le_iff₀ hN,dipole,shift_bond hμ,
    ← sub_add_eq_sub_sub,← sub_add_eq_sub_sub,mul_right_comm (J:ℝ)⁻¹]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

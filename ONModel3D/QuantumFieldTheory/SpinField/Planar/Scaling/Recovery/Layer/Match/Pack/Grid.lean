module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A cubic grid of centers strictly within the main cell.
The physical probe radius is fixed independently of the number
of microscopic sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open StatisticalMechanics QFTInfra.Foundation Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Scaling.Equator.Window.Prediction (gap gap_cast)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

def grid (n : ℕ) (i : ↥(box n)) : Point 2 := (4*((n:ℝ)+1))⁻¹ • embed i.val

def limit (n u : ℕ) := (512*((u:ℝ)+1)*((n:ℝ)+1))⁻¹

theorem limit_pos (n u : ℕ) : 0 < limit n u := by unfold limit; positivity

theorem grid_card (n : ℕ) : n ≤ Fintype.card ↥(box n) := by
  rw [Fintype.card_coe,box_card]
  exact (show n ≤ 2*n+1 by omega).trans (Nat.le_self_pow (by decide) _)

theorem grid_norm (n : ℕ) (i : ↥(box n)) : ‖grid n i‖ ≤ 1/4 := by
  rw [grid,norm_smul,embed_norm,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mem_box_norm.mp i.property) (by positivity)).trans ?_
  field_simp
  linarith

theorem grid_gap (n : ℕ) (i j : ↥(box n)) (h : i ≠ j) :
    (4*((n:ℝ)+1))⁻¹ ≤ dist (grid n i) (grid n j) := by
  have hh : (1:ℝ) ≤ dist i.val j.val := by
    have hu : 0 < (gap j.val i.val : ℝ) := by
      rw [gap_cast]
      exact dist_pos.mpr (fun he => h (Subtype.ext he))
    have hv : 1 ≤ gap j.val i.val := Nat.cast_pos.mp hu
    rw [← gap_cast]
    exact_mod_cast hv
  rw [grid,grid,dist_eq_norm,← smul_sub,← map_sub,norm_smul,embed_norm,
    Real.norm_of_nonneg (by positivity),← dist_eq_norm]
  exact le_mul_of_one_le_right (by positivity) hh

theorem arrangement {n u : ℕ} {s : ℝ} (hs : 0 < s) (hb : s ≤ limit n u) :
    Arrangement u (grid n) s := by
  refine ⟨hs,hb.trans ?_,?_,grid_norm n,?_⟩
  · unfold limit
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) u]
  · refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 384*(u:ℝ))).trans ?_
    unfold limit
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) u]
  intro i j hij
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*((u:ℝ)+1))).trans
    (le_trans ?_ (grid_gap n i j hij))
  unfold limit
  field_simp
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end

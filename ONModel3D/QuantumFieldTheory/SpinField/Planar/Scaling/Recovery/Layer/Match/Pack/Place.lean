module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
import Mathlib.Tactic.Linarith

/-! Shrink and translate one nonnegative probe by the conformal
action on real tests. The same family works for the whole lattice
and for the simultaneous free-box estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open Critical QFTInfra.Foundation Scaling
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stair (Accurate Region)

variable {ψ : RealTest} {n u : ℕ} {r : Spacing}

def auxiliary (n : ℕ) (Δ : ℝ) (r : Spacing) (ψ : RealTest) (i : ↥(box n)) :=
  placeTest Δ r (grid n i) ψ

theorem placed (hp : Stair.Interior ψ) (hn : ∀ x, 0 ≤ ψ x)
    (Δ : ℝ) (r : Spacing) (x : Point 2) :
    Supported x r.val (placeTest Δ r x ψ) := by
  refine ⟨fun y => ?_,fun y hy => ?_⟩
  · rw [placeTest_apply]
    exact mul_nonneg (Real.rpow_pos_of_pos r.property _).le (hn _)
  let v := (Dilation.space r).symm (y-x)
  have hv : r.val • v = y-x := (Dilation.space r).apply_symm_apply _
  have hb : ‖v‖ ≤ 1/2 := by
    by_contra! he
    rw [placeTest_apply] at hy
    exact (right_ne_zero_of_mul hy) (hp v he)
  rw [dist_eq_norm,← hv,norm_smul,Real.norm_of_nonneg r.property.le]
  exact mul_le_of_le_one_right r.property.le (hb.trans (by norm_num))

theorem margin (hp : Stair.Interior ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hb : r.val ≤ limit n u) (Δ : ℝ) (i : ↥(box n)) (p : Point 2)
    (hh : 3/8 < ‖p‖) : auxiliary n Δ r ψ i p = 0 := by
  by_contra he
  have h := dist_triangle p (grid n i) 0
  rw [dist_zero_right,dist_zero_right] at h
  have ha := (arrangement r.property hb).small
  have hq := (placed hp hn Δ r (grid n i)).support p he
  linarith only [hh,h,ha,hq,grid_norm n i]

theorem interior (hp : Stair.Interior ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hb : r.val ≤ limit n u) (Δ : ℝ) (i : ↥(box n)) :
    Stair.Interior (auxiliary n Δ r ψ i) :=
  fun p h => margin hp hn hb Δ i p (by linarith only [h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end

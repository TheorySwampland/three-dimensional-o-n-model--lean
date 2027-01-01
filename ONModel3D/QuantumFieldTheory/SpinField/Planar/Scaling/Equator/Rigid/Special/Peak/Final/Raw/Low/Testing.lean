module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Truncated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Directions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer a common physical test to either of two nearby
reference frames. The price of the transfer is a numerical constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Equator.Quiet.Profile.Insertion (Frame)
open scoped BoundedContinuousFunction ContDiff

variable {P T : Tile} {B D A E : ℝ} {p : Point 2} {X Y : Tile.Family}
    {F : Frame} {w : Source.Lattice.Window} {W Z : Point 2 → ℝ}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Final.Moment (Test Shape Range shrink)
open Leibniz (Bounded)

variable {H M : ℝ}

def shrinkTest (g : Point 2 →ᵇ ℝ) := ((40:ℝ)⁻¹) • g

theorem test {q : Point 2} (hB : B ∈ Icc (1/2:ℝ) 10)
    (hd : dist ((1/4:ℝ) • p) (B • q) + 1/4 ≤ B)
    (g : Point 2 →ᵇ ℝ) (hg : Test (1/4) p g) : Test B q (shrinkTest g) := by
  have he (x) : shrinkTest g x = g x/40 := by
    change (40:ℝ)⁻¹*g x = _
    rw [inv_mul_eq_div]
  have hb : 0 < B := by linarith only [hB.1]
  refine ⟨fun x hx => ?_,fun x => ?_,?_⟩
  · have ha : g x ≠ 0 := fun h => hx (by rw [he,h,zero_div])
    have hh := mem_closedBall.mp (hg.localized ha)
    exact mem_closedBall.mpr ((dist_triangle x ((1/4:ℝ) • p) (B • q)).trans
      (by linarith only [hd,hh]))
  · rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 40)]
    linarith only [hg.bounded x]
  intro x y
  rw [he,he,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 40),
    div_le_iff₀ (by norm_num : (0:ℝ)<40),mul_comm]
  refine (hg.smooth x y).trans ?_
  have hh : dist x y / (1/4:ℝ) ≤ 40*(dist x y/B) := by
    rw [← mul_div_assoc,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hB.2 (dist_nonneg (x := x) (y := y))]
  refine (rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (by positivity)

theorem reading_scaled (P : Tile) (F : Frame) (w : Window)
    (i : Fin 3) (g : Point 2 →ᵇ ℝ) :
    read P F w i g = (40:ℝ) • read P F w i (shrinkTest g) := by
  funext x
  change _ = (40:ℝ) * Final.Moment.read _ _ _
    ((40:ℝ)⁻¹ • (g : Point 2 → ℝ)) _
  simp only [read,Final.Moment.read,scale_response,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem transfer {f g : Point 2 → ℝ} (hs : ContDiff ℝ ∞ g)
    (h : f = (40:ℝ) • g) (hb : Bounded g x 6 H) :
    Bounded f x 6 (40*H) := by
  intro j hj V hV
  rw [h,iteratedFDeriv_const_smul_apply (contDiff_infty.mp hs j).contDiffAt,
    _root_.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<40)]
  exact mul_le_mul_of_nonneg_left (hb j hj V hV) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end

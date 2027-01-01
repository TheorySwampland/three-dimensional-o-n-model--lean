module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Difference
import Mathlib.Tactic.Positivity

/-! A finer sensor keeps exactly the same operator family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

open Source.Gate (width width_pos origin)
open Final.Moment (Suitable depth)
open Leibniz (Controlled Priced)

namespace Tile

def resize (P : Tile) (h : ℝ) : Tile where
  t := P.t
  s := P.s
  u := P.u
  h := h
  center := P.center
  side := P.side
  speed := P.speed
  width := h*breadth P.t P.s P.center P.u

theorem resize_width (e : Patch P B) (hh : h ≤ P.h) :
    (P.resize h).width ≤ P.width := by
  rw [e.scale]
  exact mul_le_mul_of_nonneg_right hh (breadth_pos _ e.curve _ e.time.1).le

theorem resize_patch (e : Patch P B) (hh : h ∈ Ioc (0:ℝ) P.h) : Patch (P.resize h) B :=
  ⟨e.curve,e.time,⟨hh.1,hh.2.trans e.sensor.2⟩,e.positive,e.small,e.rate,e.size,rfl,
    (mul_le_mul_of_nonneg_left (resize_width e hh.2) (by norm_num : (0:ℝ) ≤ 1000)).trans
      e.narrow⟩

theorem Reader.resize_bound {R : Family} (r : Reader P F w ε W R)
    (e : Regular P B L q) (f : Regular (P.resize h) B L q) (hh : h ≤ P.h)
    (hs : Clear P W) (hC : 0 < C) (hc : ∀ z : Point 2, ‖z‖ ≤ 1 →
      Moment.Test B q (fun w => (P.test z w - (P.resize h).test z w)/C))
    (hp : ∀ i : Fin 3, ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
      Moment.Test B q g → |jet (R i) 6 z g| ≤ A) :
    |(∫ x, P.portion F w ε W x) - ∫ x, (P.resize h).portion F w ε W x| ≤
      3*(8*A*C/P.factor) := by
  have r' : Reader (P.resize h) F w ε W R := ⟨r.smooth,r.value⟩
  have hs' : Clear (P.resize h) W := fun x hx hw => hh.trans (hs x hx hw)
  unfold portion
  rw [r.integral e hs,r'.integral f hs',← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin 3) :
      |(∫ x, R i x (e.vector x)) - ∫ x, R i x (f.vector x)| ≤ 8*A*C/P.factor := by
    have he := e.price_sub f rfl hC hc (r.response i) (hp i)
    rw [← integral_sub (r.integrable_pair e i) (r'.integrable_pair f i)]
    simp only [jet_zero,map_sub] at he
    exact he
  refine (Finset.sum_le_sum fun i _ => hb i).trans_eq ?_
  simp

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end

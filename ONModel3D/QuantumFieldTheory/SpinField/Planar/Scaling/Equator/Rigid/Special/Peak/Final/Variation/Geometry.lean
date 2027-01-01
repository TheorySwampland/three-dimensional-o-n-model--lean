module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Duration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The visit depth never exceeds its clock. Thus the smoothing radius contains
a growing lattice box even at the smaller aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Source.Expansion (counter counter_nonneg)
open Peak (Sample)
variable {s : Scene hν hS hp} {r : Rates} {δ δ₀ C₀ m ε B C A K U D X : ℝ}
    {n : ℕ} {z : Sample}
open Equator.Quiet.Profile (codim)
variable {P : Pricing ν (enlarged B)} {T : Rate ν}

namespace Margin

variable (h : Margin s r δ B A C U n P T (s.depth z.L z.R z.j))
include h

theorem depth : 0 ≤ s.depth z.L z.R z.j := by linarith only [h.length]

theorem ready (hw : Width r δ) (hz : s.Valid z) :
    (s.frame r z.L z.R z.j).Ready P (s.window r z.L z.R z.j).v := by
  let m := s.depth z.L z.R z.j
  have hm : 0 ≤ m := h.depth
  have hx : m ≤ (z.j:ℝ) := time hz
  have h₀ : 8 ≤ exp (r.b*m) :=
    h.small.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hw.inner.2.trans hw.outer.2) hm))
  refine ⟨Nat.cast_nonneg _,show 0 < exp (-r.b*m)^2 by positivity,?_,?_,?_⟩
  · change (P.size:ℝ) ≤ exp (-r.b*m)^2 * exp z.j
    refine h.fine.trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [hx,mul_le_mul_of_nonneg_right hw.first.2 hm]
  · change P.U * exp (-r.b*m)^2 ≤ exp (-r.b*m)
    rw [neg_mul,exp_neg,sq,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact h.room)
  change 8*exp (-r.b*m) ≤ 1
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  exact h₀

theorem windows (hw : Width r δ) :
    let w := s.window r z.L z.R z.j
    let X := exp (s.depth z.L z.R z.j)
    w.v ≤ w.u ∧ 8*w.u ≤ 1 ∧ 20*w.u ≤ w.a ∧ 1 ≤ w.L ∧ w.L ≤ X ∧ w.v⁻¹ ≤ X := by
  let m := s.depth z.L z.R z.j
  have hm : 0 ≤ m := h.depth
  have hb := hw.first.2.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  dsimp only [Scene.window,Window.shrink]
  refine ⟨exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hw.inner.2.trans hw.outer.2)) hm),?_,
    mul_le_mul_of_nonneg_right hw.factor (exp_pos _).le,
    one_le_exp (mul_nonneg hw.outer.1.le hm),
    exp_le_exp.mpr (mul_le_of_le_one_left hm (hw.outer.2.trans hb)),?_⟩
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
    exact h.small
  rw [neg_mul,exp_neg,inv_inv,exp_le_exp]
  exact mul_le_of_le_one_left hm hb

theorem scales (hw : Width r δ) :
    let m := s.depth z.L z.R z.j
    let X := exp m
    let D := exp (epsilon r δ*m)
    Power X 1 D ∧ Power X 1 (s.window r z.L z.R z.j).v⁻¹ := by
  have hx := exp_le_exp.mpr (mul_le_of_le_one_left h.depth hw.epsilon.2)
  have hy := h.bound.trans hx
  exact ⟨Power.base hy (exp_pos _).le hx,Power.base hy
    (by dsimp only [Scene.window,Window.shrink]; positivity) (h.windows hw).2.2.2.2.2⟩

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

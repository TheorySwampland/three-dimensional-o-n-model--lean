module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Fibre
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical sensor is a jointly continuous kernel, supported in
a fixed ball in the original physical coordinates of this tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

open Equator.Quiet.Profile.Insertion (cut_zero cut_smooth)

theorem scale_continuous : Continuous P.scale := by
  have ht : Continuous (fun x => atPoint P.s (P.source x)) := by
    unfold atPoint Tile.source
    fun_prop
  have hd : Continuous (fun x => slot (atPoint P.s (P.source x)) P.u) := by
    simp only [slot,quadratic_dot,dotProduct]
    fun_prop
  have hc : Continuous (fun x => chartScale P.t P.s (P.source x)) := by
    simp only [chartScale,exp_shiftTime _ e.curve.le,D,Q,quadratic_dot,dotProduct,Tile.source]
    fun_prop
  have hb : Continuous (fun x => breadth P.t P.s (P.source x) P.u) :=
    hc.div (hd.pow 2) (fun x => (sq_pos_of_pos (slot_pos _ e.time.1)).ne')
  exact continuous_const.div (continuous_const.mul hb)
    fun _ => (mul_pos e.sensor.1 (breadth_pos _ e.curve _ e.time.1)).ne'

theorem tilt_continuous : Continuous P.tilt := by
  have ht : Continuous (fun x => atPoint P.s (P.source x)) := by
    unfold atPoint Tile.source
    fun_prop
  have hd : Continuous (fun x => slot (atPoint P.s (P.source x)) P.u) := by
    simp only [slot,quadratic_dot,dotProduct]
    fun_prop
  exact (continuous_const.div hd (fun _ => (slot_pos _ e.time.1).ne')).smul ht

theorem kernel_continuous : Continuous (Function.uncurry P.kernel) := by
  let g (v : Point 2 × Point 2) :=
    (P.tilt v.1,P.width⁻¹ • P.scale v.1 • (v.2-P.sample v.1))
  have hs : Continuous P.sample :=
    (moving_differentiable P.t e.curve.le e.time.1).continuous.comp
      (continuous_const.add (continuous_const_smul P.side))
  have hl := e.scale_continuous
  have ht := e.tilt_continuous
  have hg : Continuous g := by unfold g; fun_prop
  have hm : Continuous (Function.uncurry localKernel ∘ g) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hq : ‖(g v).1‖ ≤ 1/100 := (skew_bound _ e.time e.sensor.1.le).trans e.sensor.2
    exact ContinuousAt.comp (f := g) (g := Function.uncurry localKernel)
      (localKernel_smooth hq (g v).2).continuousAt hg.continuousAt
  exact ((cut_smooth _).continuous.comp continuous_fst).mul
    ((continuous_const.mul ((hl.comp continuous_fst).pow 3)).mul hm)

omit e in
theorem kernel_zero (hx : 1 ≤ ‖x‖) (w : Point 2) : P.kernel x w = 0 := by
  rw [kernel,cut_zero (by norm_num : (0:ℝ) < 1/4) (by linarith only [hx]),zero_mul]

theorem kernel_support (x : Point 2) :
    Function.support (P.kernel x) ⊆ closedBall (B • q) B := by
  intro w hw
  by_cases hx : 1 ≤ ‖x‖
  · exact (hw (kernel_zero hx w)).elim
  have hl := e.localize _ (le_of_not_ge hx)
  have h₁ : 1/64 ≤ P.scale x := (e.bounded _ (le_of_not_ge hx)).2.1.1
  have h₂ : 0 < P.scale x := by linarith only [h₁]
  have h₃ : ‖P.width⁻¹ • P.scale x • (w-P.sample x)‖ < 12 := by
    by_contra! h
    exact hw (by rw [kernel,localKernel_large _ h,mul_zero,mul_zero])
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr e.narrow).le,
    Real.norm_of_nonneg h₂.le,inv_mul_lt_iff₀ e.narrow,← dist_eq_norm] at h₃
  refine (dist_triangle w (P.sample x) (B • q)).trans ?_
  linarith only [hl,h₃,mul_le_mul_of_nonneg_right h₁ (dist_nonneg (x := w) (y := P.sample x))]

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end

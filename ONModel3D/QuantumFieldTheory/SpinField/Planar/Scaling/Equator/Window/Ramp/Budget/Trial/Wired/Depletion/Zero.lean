module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support

/-! At a remote endpoint with zero initial radius, all outgoing
jumps vanish. The upper bound therefore extends to that case without
dividing by the square root of the endpoint radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open NonGaussian.Bridge NonGaussian.Bridge.Chain.Signed
open Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {x : I} {S : Finset I}

theorem isolated {y : I} (hx : q x = 0) (hy : x ≠ y) :
    response (environment g q) 1 x y = 0 := by
  have h (j) : (environment g q).jump x j = 0 := by
    rw [environment_jump,hx,Real.sqrt_zero,zero_mul,zero_mul]
  refine le_antisymm (ENNReal.ofReal_eq_zero.mp ?_) (response_nonneg ..)
  rw [← ordinary_total _ zero_le_one,tsum_eq_zero_iff]
  intro w
  by_contra hn
  obtain ⟨ha,hb⟩ := ordinary_ends _ _ hn
  cases w with
  | nil => simp at ha
  | cons i w =>
    have he : i = x := Option.some.inj ha
    subst i
    cases w with
    | nil => exact hy (Option.some.inj hb)
    | cons j w =>
      exact (ordinary_step (u := []) (i := x) (j := j) (v := w) hn) (h j)

theorem fixed_zero (hx : q x = 0) (hs : x ∉ S) :
    fixed (environment g q) x S = 0 := by
  refine le_antisymm ((fixed_sum (environment g q) x S S id
    (fun i hi => ⟨i,hi,rfl⟩)).trans_eq ?_) (fixed_nonneg ..)
  exact Finset.sum_eq_zero fun i hi => isolated g hx (fun he => hs (he.symm ▸ hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

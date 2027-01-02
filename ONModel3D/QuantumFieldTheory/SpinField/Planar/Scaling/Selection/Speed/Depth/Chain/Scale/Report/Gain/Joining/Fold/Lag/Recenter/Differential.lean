module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Scale
import Mathlib.Tactic.Abel

/-! The two actual translated polynomials stay close after differentiating in a moving unit direction. The two finite differences are taken at identical cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type*} [NormedAddCommGroup X]

open Selection.Path.Secant (derivative)

variable [NormedSpace ℝ X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : Family σ X Y} {x y z : σ → X} {d : σ → Y}

theorem derivative_agree
    (ha : PositiveScale f a) (hp : Controlled f (radius a) P) (hq : Controlled f (radius a) Q)
    (hx : x =O[f] a) (hy : y =O[f] a)
    (he : ∀ u : σ → X, u =O[f] a →
      Agree f a (fun m => jet P m (x+u)) (fun m s => d s + jet Q m (y+u) s))
    (hz : z =O[f] fun _ => (1:ℝ)) :
    Agree f a (fun m s => jet (derivative P) m x s (z s))
      (fun m s => jet (derivative Q) m y s (z s)) := by
  intro N
  let A := N+1
  let R := (A+1)*2
  let t := fun s => a s ^ (A+1) • z s
  have ht : t =O[f] a := by
    have hv := norm_power ha.zero (show 1 ≤ A+1 by omega)
    simp only [← norm_pow,pow_one,isBigO_norm_left,isBigO_norm_right] at hv
    simpa only [smul_eq_mul,mul_one] using hv.smul hz
  have h₀ := he 0 (isBigO_zero _ _) R
  rw [add_zero,add_zero] at h₀
  have hb : a =O[f] fun _ => (1:ℝ) := by
    exact IsBigO.of_norm_eventuallyLE (ha.zero.norm.eventually_le_const (by simp : ‖(0:ℝ)‖ < 1))
  filter_upwards [h₀,he t ht R,eventually_ge_atTop R] with m hm hm' hr
  have h₁ := perturbation (weighted_bound ha hp) ha.zero hx (Nat.succ_pos A) hz hr
  have h₂ := perturbation (weighted_bound ha hq) ha.zero hy (Nat.succ_pos A) hz hr
  have h₃ := hb.smul (hm'.sub hm)
  simp only [smul_eq_mul,one_mul] at h₃
  apply scaled_cut ha
  apply cancel_power ha
  refine (h₃.sub (h₁.sub h₂)).congr_left fun i => ?_
  simp only [weighted_jet,weighted_deriv,t,smul_sub,smul_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end

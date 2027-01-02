module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Argument
import Mathlib.Tactic.Linarith

/-! At a bounded lower row the nonlinear difference is little-o of the change of argument. The measured drift is flat to first order, so its whole polynomial has this same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type*} [NormedAddCommGroup X]

variable [NormedSpace ℝ X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Family σ X Y} {x y : σ → X} {m : ℕ}
open Selection.Path.Secant (derivative)

theorem linear (p : Family σ X Y) (x y : σ → X) (u : σ) :
    jet p 1 x u - jet p 1 y u = origin (p u).derivSeries (x u-y u) := by
  have he : p u 0 (fun _ => x u) = p u 0 (fun _ => y u) :=
    congrArg (p u 0) (Subsingleton.elim _ _)
  rw [map_sub,origin_deriv,origin_deriv]
  simp only [jet_eq_sum,sum_range_succ,sum_range_zero,zero_add,term,he,add_sub_add_left_eq_sub]

theorem nonlinear_small (ha : PositiveScale f a) (hp : BoundedCoeff f p)
    (hx : x =O[f] room a) (hy : y =O[f] room a) (m : ℕ) :
    (fun u => nonlinear p m x u - nonlinear p m y u) =o[f] fun u => x u - y u := by
  have hr := positive ha
  have h : Controlled f (radius a) p := fun n => slow_of_bound hr (hp n)
  obtain ⟨C,hC,h₁⟩ := (h.lipschitz hr hx hy m).exists_pos
  refine isLittleO_iff.mpr fun ε hε => ?_
  have h₂ := (rate_small hr (by norm_num : (0:ℝ) < 3/4)).const_mul C
  filter_upwards [h₁.bound,h₂.eventually_le_const (by simpa using hε : C*0 < ε)]
    with u hu hs
  rw [Real.norm_of_nonneg (mul_nonneg (rate_pos ..).le (norm_nonneg _)),← mul_assoc] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem linear_combination (p : Family σ X Y) (x y : σ → X) (hm : 1 ≤ m) (u : σ) :
    nonlinear p m x u - nonlinear p m y u + origin (p u).derivSeries (x u-y u) =
      jet p m x u - jet p m y u := by
  rw [nonlinear_eq _ hm,nonlinear_eq _ hm,← linear]
  abel

theorem jet_small (ha : PositiveScale f a) (hp : BoundedCoeff f p)
    (h₀ : Tendsto (fun u => origin (p u).derivSeries) f (𝓝 0))
    (hx : x =O[f] room a) (hy : y =O[f] room a) (hm : 1 ≤ m) :
    (fun u => jet p m x u - jet p m y u) =o[f] fun u => x u - y u := by
  have h : (fun u => origin (p u).derivSeries (x u-y u)) =o[f] fun u => x u - y u := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h₀).eventually_le_const hε]
      with u hu
    exact ((origin (p u).derivSeries).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  exact ((nonlinear_small ha hp hx hy m).add h).congr_left (linear_combination p x y hm)

theorem jet_lipschitz (ha : PositiveScale f a) (hp : BoundedCoeff f p)
    (hx : x =O[f] room a) (hy : y =O[f] room a) (hm : 1 ≤ m) :
    (fun u => jet p m x u - jet p m y u) =O[f] fun u => x u - y u := by
  have h : (fun u => origin (p u).derivSeries (x u-y u)) =O[f] fun u => x u - y u := by
    obtain ⟨C,_,hC⟩ := (bounded_deriv hp 0).exists_pos
    apply IsBigO.of_bound C
    filter_upwards [hC.bound] with u hu
    rw [norm_one,mul_one] at hu
    have he : ‖origin (p u).derivSeries‖ ≤ C := by
      simpa only [prod_const,card_univ,Fintype.card_fin,pow_zero,mul_one] using!
        ((p u).derivSeries 0).le_of_opNorm_le hu (fun _ => 0)
    exact ((origin (p u).derivSeries).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  exact ((nonlinear_small ha hp hx hy m).isBigO.add h).congr_left
    (linear_combination p x y hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end

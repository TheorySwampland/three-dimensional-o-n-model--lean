module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import Mathlib.Tactic.Ring

/-! The axial magnetic line has the same derivative under a
localized translation of its second leg and under exponential dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open Equator
open Equator.Rigid (line)
open FirstZero.Ball (RealWord)
open NonGaussian.Harmonic.Pair (axisPoint)

theorem magnetic_kernel_permute (Q : FieldLaw 2) {n : ℕ} (l : Fin n → Fin 2)
    (x : Config 2 n) (e : Equiv.Perm (Fin n)) :
    Magnetic.kernel Q n (l ∘ e) (x ∘ e) = Magnetic.kernel Q n l x := by
  classical
  by_cases hx : Function.Injective x
  · simp only [Magnetic.kernel, ite_eq_left hx, ite_eq_left (hx.comp e.injective)]
    refine congrArg (fun f : ℕ → ℝ => limUnder atTop f) ?_
    funext m
    unfold RealWord mixedMoment
    apply integral_congr_ae
    exact Eventually.of_forall fun ω =>
      Equiv.prod_comp e (fun i => ω (componentTest (l i) (Rotation.probes x m i)))
  · have he : ¬Function.Injective (x ∘ e) := by
      intro h
      apply hx
      intro i j hij
      have h₁ : (x ∘ e) (e.symm i) = (x ∘ e) (e.symm j) := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij
      exact e.symm.injective (h h₁)
    simp only [Magnetic.kernel, ite_eq_right hx, ite_eq_right he]

theorem magnetic_pair_swap (Q : FieldLaw 2) (u v : Point 2) :
    Magnetic.kernel Q 2 (fun _ => 0) ![u,v] = Magnetic.kernel Q 2 (fun _ => 0) ![v,u] := by
  let e := Equiv.swap (0 : Fin 2) 1
  have he : (![u,v] : Config 2 2) ∘ e = ![v,u] := by
    funext i
    fin_cases i <;> simp [e]
  have h := magnetic_kernel_permute Q (fun _ : Fin 2 => 0) ![u,v] e
  rw [he] at h
  exact h.symm

theorem line_derivative_of_velocity {Q : FieldLaw 2} {r b : ℝ} {v : Fin 3 → Point 2 → ℝ}
    (h₀ : ∀ j, v j 0 = 0) (hp : ∀ j, v j (axisPoint r) = axisPoint r j)
    (h : HasDerivAt (fun t : ℝ => Magnetic.kernel Q 2 (fun _ => 0)
      (fun k => ![0,axisPoint r] k + t • (fun j => v j (![0,axisPoint r] k)))) b 0) :
    HasDerivAt (fun t => line Q (r * Real.exp t)) b 0 := by
  have hpath (t : ℝ) : (fun k => ![0,axisPoint r] k + t • (fun j => v j (![0,axisPoint r] k))) =
      (![0,axisPoint (r*(1+t))] : Config 2 2) := by
    funext k
    fin_cases k
    · have hz : (fun j => v j 0) = (0 : Point 2) := funext h₀
      change (0 : Point 2) + t • (fun j => v j 0) = 0
      simp [hz]
    · have hv : (fun j => v j (axisPoint r)) = axisPoint r := funext hp
      change axisPoint r + t • (fun j => v j (axisPoint r)) = axisPoint (r*(1+t))
      rw [hv]
      funext j
      by_cases hj : j = 0
      · subst j
        simp [axisPoint]
        ring
      · simp [axisPoint, hj]
  have hlabel : (![0,0] : Fin 2 → Fin 2) = fun _ => 0 := by
    funext k
    fin_cases k <;> rfl
  have hl : HasDerivAt (fun t => line Q (r*(1+t))) b 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hpath, line]
    exact (congrArg (fun l => Magnetic.kernel Q 2 l ![axisPoint (r*(1+t)),0]) hlabel).trans
      (magnetic_pair_swap Q (axisPoint (r*(1+t))) 0)
  have ht : HasDerivAt (fun t : ℝ => Real.exp t - 1) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).sub_const 1
  have hh := hl.comp_of_eq 0 ht (by simp)
  have he : (fun t => line Q (r*(1+t))) ∘ (fun t => Real.exp t - 1) =
      fun t => line Q (r * Real.exp t) := by
    funext t
    change line Q (r*(1+(Real.exp t-1))) = line Q (r*Real.exp t)
    congr 1
    ring
  simpa only [he, mul_one] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

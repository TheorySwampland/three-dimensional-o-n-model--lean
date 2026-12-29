module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Physical
public import UniqueCFT.Conformal.Domain.Tube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Start on a positive heat slice and continue separately in time
at each fixed spatial position. The resulting boundary values lie on
the same tube as the two lightlike continuations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter MeasureTheory StatisticalMechanics Complex Set
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)
open Recovery.Plane.Cone.Physical (shift)
open UniqueCFT.Diamond.Domain (UpperBound)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "τ" => time hν (nested_le U hW) ht

private theorem real_time {x y : Hilbert hν (nested_le U hW) ht}
    {f : Triple → ℂ} (hf : DifferentiableOn ℂ f (tube 1))
    (he : ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift hν hW ht ((a:ℂ)*I) (τ ((s:ℂ)*I) y)⟫_ℂ)
    (hd : 0 < d) (a b : ℝ) :
    f ((d:ℂ)-I*b,(a:ℂ),0) =
      ⟪x,shift hν hW ht ((a:ℂ)*I) (τ b (τ ((d:ℂ)*I) y))⟫_ℂ := by
  let γ (w : ℂ) : Triple := ((d:ℂ)-I*w,a,0)
  let B := shift hν hW ht ((a:ℂ)*I)
  let Y := τ ((d:ℂ)*I) y
  have hγ : Differentiable ℂ γ := by unfold γ; fun_prop
  have hsub : MapsTo γ {z : ℂ | 0 ≤ z.im} (tube 1) := by
    intro z hz
    change 0 ≤ z.im at hz
    simp [γ,tube,Complex.mul_re]
    linarith only [hd,hz]
  rw [← ContinuousLinearMap.adjoint_inner_left B]
  refine Trace.heat_unique (F := f ∘ γ) (G := fun z => ⟪B.adjoint x, τ z Y⟫_ℂ)
    (hf.comp hγ.differentiableOn (fun z hz => hsub ((show 0 < z.im from hz).le)))
    (Light.Plane.time_holomorphic hν _ _ _ _)
    (hf.continuousOn.comp hγ.continuous.continuousOn hsub)
    ((innerSL ℂ (B.adjoint x)).continuous.comp_continuousOn
      (Light.Plane.time_continuous hν _ _ Y)) ?_ b
  intro s hs
  have hw : (d:ℂ)-I*(s*I) = ((s+d:ℝ):ℂ) := by
    rw [mul_comm I, mul_assoc, I_mul_I, mul_neg_one, sub_neg_eq_add, add_comm, ofReal_add]
  change f ((d:ℂ)-I*(s*I),a,0) = ⟪B.adjoint x,τ (s*I) (τ (d*I) y)⟫_ℂ
  rw [hw,he _ (add_pos hs hd),ofReal_add,add_mul,Light.Plane.time_add hν _ _
    (by simpa using hs.le) (by simpa using hd.le),mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_left]

theorem heated_axis (v : ℝ) (hv : |v| ≤ 1)
    (x y : Hilbert hν (nested_le U hW) ht) (hd : 0 < d) :
    ∃ F : ℂ → ℂ, UpperBound F (‖x‖*‖y‖) ∧ ∀ s : ℝ,
      F s = ⟪x, shift hν hW ht (((v*(s/2):ℝ):ℂ)*I)
        (τ ((s/2:ℝ):ℂ) (τ ((d:ℂ)*I) y))⟫_ℂ := by
  obtain ⟨f,hf,hb,he⟩ := physical_tube hν hW ht x y
  let γ (w : ℂ) : Triple := ((d:ℂ)-I*(w/2), v*(w/2), 0)
  have hγ : Differentiable ℂ γ := by unfold γ; fun_prop
  have hsub : MapsTo γ {z : ℂ | 0 ≤ z.im} (tube 1) := by
    intro z hz
    have ha : 0 ≤ (z/2).im := by
      have he' := congrArg Complex.im (add_halves z)
      rw [Complex.add_im] at he'
      linarith only [show 0 ≤ z.im from hz,he']
    have hle : |v * (z/2).im| ≤ (z/2).im := by
      rw [abs_mul,abs_of_nonneg ha]
      exact mul_le_of_le_one_left ha hv
    simp only [γ,tube,mem_ofPred_eq,mul_im,mul_re,ofReal_im,ofReal_re,zero_mul,
      zero_im,I_im,I_re,sub_re,zero_sub,sub_neg_eq_add,one_mul,add_zero,zero_pow
      (by decide : (2:ℕ) ≠ 0),Real.sqrt_sq_eq_abs]
    exact hle.trans_lt (lt_add_of_pos_left _ hd)
  refine ⟨f ∘ γ,⟨hf.comp hγ.differentiableOn (fun z hz => hsub ((show 0 < z.im from hz).le)),
    hf.continuousOn.comp hγ.continuous.continuousOn hsub,
    fun _ hz => hb _ (hsub hz)⟩,?_⟩
  intro s
  simpa only [Function.comp_apply,γ,ofReal_mul,ofReal_div,ofReal_ofNat] using
    real_time hν hW ht (x := x) (y := y) hf he hd (v*(s/2)) (s/2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

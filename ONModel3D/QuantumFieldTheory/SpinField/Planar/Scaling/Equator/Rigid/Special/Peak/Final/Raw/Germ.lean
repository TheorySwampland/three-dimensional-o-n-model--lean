module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Reference
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed smooth local formula on bounded parameters controls
the angular derivatives of a translated test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

structure Budget (f : Point 2 → ℝ) (x : Point 2) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : Leibniz.Bounded f x 6 C

theorem Budget.mul (hf : Budget f x A) (hg : Budget g x C) :
    Budget (fun v => f v * g v) x (2^6*(A*C)) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro j hj V hV
  have ha : Leibniz.Bounded f x j A := fun k hk => hf.bound k (hk.trans hj)
  have hb : Leibniz.Bounded g x j C := fun k hk => hg.bound k (hk.trans hj)
  exact (ha.mul hf.smooth hg.smooth hb V hV).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg ha.nonneg hb.nonneg))

theorem Budget.scale (hf : Budget f x C) (ha : 0 ≤ A) :
    Budget (fun y => A*f y) x (A*C) := by
  refine ⟨contDiff_const.mul hf.smooth,?_⟩
  intro j hj V hV
  change |iteratedFDeriv ℝ j (A • f) x V| ≤ _
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp hf.smooth j).contDiffAt,
    _root_.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hf.bound j hj V hV) ha

theorem uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {m : E → Point 2 → ℝ} (h : ContDiff ℝ ∞ (Function.uncurry m)) :
    ∃ C ≥ (1:ℝ), ∀ a, ‖a‖ ≤ 100 → ∀ (x : Point 2) (f : Point 2 → ℝ),
      ContDiff ℝ ∞ f → (m a =ᶠ[𝓝 0] fun v => f (x+v)) → Budget f x C := by
  obtain ⟨C,hC,hc⟩ := Source.Gate.uniform h (R := 100) (by norm_num) 6
  refine ⟨C,hC,fun a ha x f hf he => ⟨hf,?_⟩⟩
  intro j hj V hV
  have hh := (he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
  rw [iteratedFDeriv_comp_add_left,add_zero] at hh
  rw [← hh]
  exact (hc j hj a ha V hV).1

theorem polynomial_regular : ContDiff ℝ ∞ (Function.uncurry polynomial) := by
  change ContDiff ℝ ∞ (fun v : Coefficient × Point 2 => polynomial v.1 v.2)
  simp only [polynomial,quadratic_dot,dotProduct]
  fun_prop

theorem safe_regular : ContDiff ℝ ∞ safe := contDiff_const.add
  ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

theorem safe_local (a : Coefficient) :
    ∀ᶠ v in 𝓝 (0:Point 2), safe (polynomial a v) = polynomial a v ∧ 0 < polynomial a v := by
  have hp : 1/16 < polynomial a 0 := by rw [polynomial_zero]; norm_num
  have hc : Continuous (polynomial a) := polynomial_regular.continuous.uncurry_left _
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with v h
  exact ⟨safe_eq h.le,(by norm_num : (0:ℝ)<1/16).trans h⟩

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end

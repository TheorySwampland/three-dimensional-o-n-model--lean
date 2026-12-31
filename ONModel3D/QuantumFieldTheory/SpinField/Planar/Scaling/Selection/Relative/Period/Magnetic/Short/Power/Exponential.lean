module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Character
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Truncated exponential of the magnetic dimension. The identity is evaluated
after specialization so no topology is required on a coefficient ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power

open Filter MvPowerSeries Finset
open scoped Topology

variable {σ : Type} (t : MvPowerSeries σ ℝ) {f g : ℝ → ℝ}

theorem add (hf : AnalyticAt ℝ f (constantCoeff t)) (hg : AnalyticAt ℝ g (constantCoeff t)) :
    lift t (fun x => f x + g x) = lift t f + lift t g := by
  change subst _ (Germ.formal (fun x => (f ∘ shift t) x + (g ∘ shift t) x)) = _
  rw [Germ.formal_add (hf.comp_of_eq (shift_analytic t) (shift_zero t))
    (hg.comp_of_eq (shift_analytic t) (shift_zero t)),subst_add (hasSubst_of_constantCoeff_zero (centered t))]
  rfl

theorem sub (hf : AnalyticAt ℝ f (constantCoeff t)) (hg : AnalyticAt ℝ g (constantCoeff t)) :
    lift t (fun x => f x - g x) = lift t f - lift t g := by
  change subst _ (Germ.formal (fun x => (f ∘ shift t) x - (g ∘ shift t) x)) = _
  rw [Germ.formal_sub (hf.comp_of_eq (shift_analytic t) (shift_zero t))
    (hg.comp_of_eq (shift_analytic t) (shift_zero t)),subst_sub (hasSubst_of_constantCoeff_zero (centered t))]
  rfl

theorem power (hf : AnalyticAt ℝ f (constantCoeff t)) (n : ℕ) :
    lift t (fun x => f x ^ n) = lift t f ^ n := by
  induction n with
  | zero => simp only [pow_zero,of_const,map_one]
  | succ n ih =>
    simp only [pow_succ]
    rw [mul t (f := fun x => f x ^ n) (hf.pow n) hf,ih]

private theorem polynomial (hf : AnalyticAt ℝ f (constantCoeff t)) (n : ℕ) :
    lift t (fun x => ∑ i ∈ range n, f x ^ i / (i.factorial : ℝ)) =
      ∑ i ∈ range n, lift t f ^ i * C (i.factorial : ℝ)⁻¹ := by
  induction n with
  | zero => simp only [range_zero,sum_empty,of_const,map_zero]
  | succ n ih =>
    simp only [sum_range_succ]
    have h : AnalyticAt ℝ (fun x => ∑ i ∈ range n, f x ^ i / (i.factorial : ℝ)) (constantCoeff t) :=
      Finset.analyticAt_fun_sum _ fun i _ => (hf.pow i).div_const
    rw [add t (g := fun x => f x ^ n / (n.factorial : ℝ)) h (hf.pow n).div_const,ih]
    congr 1
    simp only [div_eq_mul_inv]
    rw [mul t (f := fun x => f x ^ n) (hf.pow n) analyticAt_const,power t hf,of_const]

variable {A : Type} [CommRing A] [Algebra ℝ A] (φ : MvPowerSeries σ ℝ →ₐ[ℝ] A)

theorem exponential (hf : AnalyticAt ℝ f (constantCoeff t)) (hf₀ : f (constantCoeff t) = 0)
    {n : ℕ} (hn : φ (lift t f) ^ n = 0) :
    φ (lift t (fun x => Real.exp (f x))) =
      ∑ i ∈ range n, (i.factorial : ℝ)⁻¹ • (φ (lift t f) ^ i) := by
  obtain ⟨F,hF,he⟩ := (show AnalyticAt ℝ Real.exp 0 from analyticAt_id.rexp').exists_eventuallyEq_sum_add_pow_mul n
  have h₁ : (fun x => Real.exp (f x)) =ᶠ[𝓝 (constantCoeff t)]
      fun x => (∑ i ∈ range n, f x ^ i / (i.factorial : ℝ)) + f x ^ n * (F ∘ f) x := by
    have ht : Tendsto f (𝓝 (constantCoeff t)) (𝓝 0) := hf₀ ▸ hf.continuousAt.tendsto
    filter_upwards [ht.eventually he] with x hx
    simpa only [iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.exp_zero,smul_eq_mul,mul_one,
      Function.comp_apply] using hx
  have hp : AnalyticAt ℝ (fun x => ∑ i ∈ range n, f x ^ i / (i.factorial : ℝ)) (constantCoeff t) :=
    Finset.analyticAt_fun_sum _ fun i _ => (hf.pow i).div_const
  have hg := hF.comp_of_eq hf hf₀
  rw [congr t h₁,add t (g := fun x => f x ^ n * (F ∘ f) x) hp ((hf.pow n).mul hg),mul t (f := fun x => f x ^ n) (hf.pow n) hg,power t hf,
    polynomial t hf,map_add,map_mul,map_pow,hn,zero_mul,add_zero,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,Algebra.smul_def,mul_comm,show φ (C _) = _ from φ.commutes _]

variable (b : ℝ) {Δ : ℝ}

def offset (Δ : ℝ) := C Δ - dimension t b

theorem offset_zero (hb : 1 < b) (ht : constantCoeff t = b^(-Δ)) :
    constantCoeff (offset t b Δ) = 0 := by
  rw [offset,map_sub,constantCoeff_C,dimension_at t b hb ht,sub_self]

theorem character_exp (hb : 1 < b) (ht : constantCoeff t = b^(-Δ))
    {n : ℕ} (hn : φ (offset t b Δ) ^ n = 0) (s : ℝ) :
    φ (character t b (Real.exp (-s))) = Real.exp (-s*Δ) •
      ∑ i ∈ range n, ((i.factorial : ℝ)⁻¹ * s^i) • (φ (offset t b Δ) ^ i) := by
  have ha := degree_analytic b (show 0 < constantCoeff t by
    rw [ht]; exact Real.rpow_pos_of_pos (one_pos.trans hb) _)
  let F := fun x => s * (Δ - degree b x)
  have hf : AnalyticAt ℝ F (constantCoeff t) := analyticAt_const.mul (analyticAt_const.sub ha)
  have h₀ : F (constantCoeff t) = 0 := by
    simp only [F,ht,degree_at b hb,sub_self,mul_zero]
  have h₁ : φ (lift t F) = s • φ (offset t b Δ) := by
    dsimp only [F]
    rw [mul t (f := fun _ => s) (g := fun x => Δ - degree b x) analyticAt_const (analyticAt_const.sub ha),sub t analyticAt_const ha,
      of_const,of_const,map_mul,Algebra.smul_def,show φ (C s) = _ from φ.commutes s]
    rfl
  have h₂ : φ (lift t F) ^ n = 0 := by rw [h₁,smul_pow,hn,smul_zero]
  have h₃ : (fun x => (Real.exp (-s)) ^ degree b x) =
      fun x => Real.exp (-s*Δ) * Real.exp (F x) := by
    funext x
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
    dsimp only [F]
    congr 1
    ring
  rw [character,h₃,mul t (f := fun _ => Real.exp (-s*Δ)) (g := fun x => Real.exp (F x)) analyticAt_const hf.rexp',of_const,map_mul,
    show φ (C (Real.exp (-s*Δ))) = _ from φ.commutes _,← Algebra.smul_def,
    exponential t φ hf h₀ h₂,h₁]
  simp only [smul_pow,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power
end

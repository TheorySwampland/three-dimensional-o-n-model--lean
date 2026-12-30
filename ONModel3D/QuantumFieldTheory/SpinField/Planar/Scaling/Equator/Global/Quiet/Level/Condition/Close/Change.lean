module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local comparison under a distant change of measure. The second
moment of the likelihood is needed only for the original measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory Finset
open Equator.Prior.Volume (Weight Config haar mean blend continuous_blend integrable integral_mean
  continuous_mean)
open Turn (ensemble)

variable {w v : Weight} {S D : Finset Site} {R : Config → ℝ}

theorem project_l1 (S : Finset Site) {F G : Config → ℝ} (hf : Continuous F) (hg : Continuous G) :
    (∫ σ, |mean S F σ - mean S G σ| ∂haar) ≤ ∫ σ, |F σ - G σ| ∂haar := by
  have hc : Continuous (fun σ => |F σ - G σ|) := (hf.sub hg).abs
  rw [← integral_mean S hc]
  refine integral_mono (integrable (((continuous_mean hf S).sub (continuous_mean hg S)).abs) haar)
    (integrable (continuous_mean hc S) haar) fun σ => ?_
  have h : Continuous fun τ => blend S σ τ := (continuous_blend S).comp (Continuous.prodMk_right σ)
  have h₁ : Integrable (fun τ => F (blend S σ τ)) haar := integrable (hf.comp h) haar
  have h₂ : Integrable (fun τ => G (blend S σ τ)) haar := integrable (hg.comp h) haar
  rw [mean,mean,mean,← integral_sub h₁ h₂]
  exact abs_integral_le_integral_abs

private theorem weighted_aux (k a b : ℝ) :
    k * (a^2 - b^2) ≤ k^2 * (a^2+b^2) + (a-b)^2 := by
  linarith only [sq_nonneg (a-b-k*a),sq_nonneg (a-b-k*b),sq_nonneg (k*a),sq_nonneg (k*b)]

theorem weighted (r : ℝ) {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    t * |r*x - r*y| ≤ t^2 * (r^2*x + r^2*y) +
      (x * (Real.log x - Real.log y) + (y-x)) := by
  have hc := root_cost hx.le hy.le (fun h => (hy.ne' h).elim)
  have h₁ := weighted_aux (t*r) (√x) (√y)
  have h₂ := weighted_aux (t*r) (√y) (√x)
  rw [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le] at h₁ h₂
  rw [← abs_of_pos ht,← abs_mul,sq_abs,abs_le]
  constructor <;> linarith only [hc,h₁,h₂]

theorem variation_bound (hs : Disjoint S D) (hd : DependsOn R (D : Set Site))
    (hc : Continuous R) (he : ∀ σ, v.f σ = R σ * w.f σ) {t : ℝ} (ht : 0 < t) :
    t * variation v w S ≤ t^2 * (2 * w.expect (fun σ => R σ ^ 2)) +
      Equator.Prior.cmi (ensemble w) ∅ S D := by
  let p := w.dens (S ∪ D)
  let q := independent w S D
  have cp := w.continuous_dens (S ∪ D)
  have cq := continuous_independent w S D
  have hq (σ) : 0 < q σ := mul_pos (w.dens_pos _ _) (w.dens_pos _ _)
  have hr : w.expect R = 1 := by rw [Weight.expect,← funext he,v.one]
  have h₀ : variation v w S ≤ ∫ σ, |R σ*p σ - R σ*q σ| ∂haar := by
    have hm := product_mean w hs hd hc
    simp only [hr,mul_one] at hm
    change mean S (fun σ => R σ * q σ) = w.dens S at hm
    rw [variation,← joint_mean he hd S,← hm]
    exact project_l1 S (hc.mul cp) (hc.mul cq)
  have cr : Continuous (fun σ => R σ^2) := hc.pow _
  have dr : DependsOn (fun σ => R σ^2) (D : Set Site) :=
    fun _ _ h => congrArg (· ^ 2) (hd h)
  have h₁ : (∫ σ, R σ^2*p σ + R σ^2*q σ ∂haar) = 2*w.expect (fun σ => R σ^2) := by
    have i₁ : Integrable (fun σ => R σ^2*p σ) haar := integrable (cr.mul cp) haar
    have i₂ : Integrable (fun σ => R σ^2*q σ) haar := integrable (cr.mul cq) haar
    rw [integral_add i₁ i₂,two_mul]
    exact congrArg₂ (· + ·) (w.expect_mean cr (S := S ∪ D)
      (fun _ _ h => dr fun x hx => h x (mem_union_right _ hx))).symm (product_integral w hs dr cr)
  have cc : Continuous (fun σ => p σ * (Real.log (p σ) - Real.log (q σ))) :=
    cp.mul ((w.continuous_log _).sub (cq.log fun σ => (hq σ).ne'))
  have h₂ : (∫ σ, p σ * (Real.log (p σ) - Real.log (q σ)) + (q σ - p σ) ∂haar) =
      Equator.Prior.cmi (ensemble w) ∅ S D := by
    have i₁ : Integrable (fun σ => q σ - p σ) haar := integrable (cq.sub cp) haar
    rw [integral_add (integrable cc haar) i₁,
      integral_sub (integrable cq haar) (integrable cp haar)]
    unfold q p
    rw [product_one w hs,unit_integral,sub_self,add_zero,information w hs]
  have i₁ : Integrable (fun σ => t^2 * (R σ^2*p σ + R σ^2*q σ)) haar :=
    integrable (((cr.mul cp).add (cr.mul cq)).const_mul _) haar
  have i₂ : Integrable (fun σ => p σ * (Real.log (p σ) - Real.log (q σ)) + (q σ - p σ)) haar :=
    integrable (cc.add (cq.sub cp)) haar
  have i₃ : Integrable (fun σ => t * |R σ*p σ - R σ*q σ|) haar :=
    integrable (((hc.mul cp).sub (hc.mul cq)).abs.const_mul _) haar
  refine (mul_le_mul_of_nonneg_left h₀ ht.le).trans ?_
  rw [← h₁,← h₂,← integral_const_mul,← integral_const_mul,← integral_add i₁ i₂]
  exact integral_mono i₃ (i₁.add i₂) fun σ => weighted (R σ) ht (w.dens_pos _ σ) (hq σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end

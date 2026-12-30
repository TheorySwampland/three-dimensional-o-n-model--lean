module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! Approximate a reading simultaneously in the full and the cut law.
This keeps the endpoint first moments in the covariance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Gap
open Price (mean mean_eq)
open scoped Topology

variable {Ω D : Finset Site} {a : Site → ℝ} {R n : ℕ} {k C : ℝ} {F G : Observable}

def attenuation (k : ℝ) (n : ℕ) : ℝ := Real.sqrt (totalCost k * factor k ^ n)

theorem attenuation_nonneg (k : ℝ) (n : ℕ) : 0 ≤ attenuation k n := Real.sqrt_nonneg _

theorem totalCost_nonneg (k : ℝ) : 0 ≤ totalCost k :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem abs_nonneg_mean (D : Finset Site) (a : Site → ℝ) (X : Observable) :
    0 ≤ mean D a (fun σ => |X σ|) := by
  rw [mean_eq]
  exact div_nonneg (integral_nonneg fun σ => mul_nonneg (abs_nonneg _) (Price.weight_pos D a σ).le)
    (Price.mass_pos D a).le

private theorem limit_mean (D : Finset Site) (a : Site → ℝ) {f : ℕ → Observable}
    (h : ∀ i, Continuous (f i)) (hb : ∀ i σ, |f i σ| ≤ C)
    (ht : ∀ᵐ σ ∂(Report.freeLaw D).toMeasure, Tendsto (fun i => f i σ) atTop (𝓝 (F σ))) :
    Tendsto (fun i => mean D a (f i)) atTop (𝓝 (mean D a F)) := by
  have hw : Continuous (Price.weight D a) := Screen.Positive.Exterior.continuous_signal ..
  simp only [mean_eq]
  refine Tendsto.div_const (tendsto_integral_of_dominated_convergence (fun σ => C * Price.weight D a σ)
    (fun i => ((h i).mul hw).aestronglyMeasurable)
    (((Price.weight_bounded D a).integrable _).const_mul _) ?_ ?_) _
  · refine fun i => .of_forall fun σ => ?_
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (Price.weight_pos D a σ)]
    exact mul_le_mul_of_nonneg_right (hb i σ) (Price.weight_pos D a σ).le
  · exact ht.mono fun _ he => he.mul_const _

theorem Stack.borel (h : Stack Ω a k R (n+1)) (o : ↥Ω) (hR : 8 ≤ R)
    (ha : 0 ≤ a) (hk : 1 < k) (hF : IsBoundedObservable F)
    (hf : DependsOn F (↑(Ω ∩ box R) : Set Site)) (hG : IsBoundedObservable G)
    (hg : DependsOn G (↑(Ω \ box (512*radius R (n+1)-1)) : Set Site)) :
    |cov Ω a F G| ≤ attenuation k n *
      mean (Ω ∩ box (8*R)) a (fun σ => |F σ|) *
      mean (Ω \ box (8*radius R (n+1))) a (fun σ => |G σ|) := by
  let D := Ω ∩ box (8*R)
  let E := Ω \ box (8*radius R (n+1))
  obtain ⟨U,hU⟩ := hF.2
  obtain ⟨V,hV⟩ := hG.2
  obtain ⟨f,hf₁,hf₂,hf₃,hf₄,hf₅⟩ := Pressure.approximate
    (Report.freeLaw Ω) (Report.freeLaw D) hF.1 hf hU
  obtain ⟨g,hg₁,hg₂,hg₃,hg₄,hg₅⟩ := Pressure.approximate
    (Report.freeLaw Ω) (Report.freeLaw E) hG.1 hg hV
  have ht : Tendsto (fun i => mean Ω a (f i * g i)) atTop (𝓝 (mean Ω a (F*G))) := by
    refine limit_mean Ω a (C := U*V) (fun i => (hf₁ i).mul (hg₁ i)) (fun i σ => ?_) ?_
    · rw [Pi.mul_apply,abs_mul]
      exact mul_le_mul (hf₃ i σ) (hg₃ i σ) (abs_nonneg _) ((abs_nonneg _).trans (hf₃ i σ))
    · filter_upwards [hf₄,hg₄] with σ h₁ h₂ using h₁.mul h₂
  have hf' := limit_mean D a (F := fun σ => |F σ|) (f := fun i σ => |f i σ|)
    (fun i => (hf₁ i).abs) (fun i σ => (abs_abs _).le.trans (hf₃ i σ)) (hf₅.mono fun _ h => h.abs)
  have hg' := limit_mean E a (F := fun σ => |G σ|) (f := fun i σ => |g i σ|)
    (fun i => (hg₁ i).abs) (fun i σ => (abs_abs _).le.trans (hg₃ i σ)) (hg₅.mono fun _ h => h.abs)
  refine le_of_tendsto_of_tendsto
    (ht.sub ((limit_mean Ω a hf₁ hf₃ hf₄).mul (limit_mean Ω a hg₁ hg₃ hg₄))).abs
    ((hf'.const_mul (attenuation k n)).mul hg') (.of_forall fun i => ?_)
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (attenuation_nonneg _ _)
    (abs_nonneg_mean _ _ _)) (abs_nonneg_mean _ _ _))
  rw [sq_abs,mul_pow,mul_pow,attenuation,Real.sq_sqrt
    (mul_nonneg (totalCost_nonneg k) (pow_nonneg (factor_nonneg hk) n))]
  exact h.spin o hR ha hk (hf₁ i) (hf₂ i) (hg₁ i) (hg₂ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end

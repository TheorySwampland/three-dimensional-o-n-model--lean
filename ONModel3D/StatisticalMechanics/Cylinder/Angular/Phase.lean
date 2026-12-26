module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Radial
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Secant

/-! The cosine and sine of the same phase give a real covariance
whose time zero value is independent of the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Stationary (moment pair law moment_zero moment_pair)

variable (L : ℕ+) (β : ℝ) (w ψ : C(Spin N,ℝ))

def ctest : C(Layer N L, ℝ) :=
  radial L ⟨fun x => w x * Real.cos (ψ x), w.continuous.mul (Real.continuous_cos.comp ψ.continuous)⟩

def stest : C(Layer N L, ℝ) :=
  radial L ⟨fun x => w x * Real.sin (ψ x), w.continuous.mul (Real.continuous_sin.comp ψ.continuous)⟩

def mass := ∫ s, (radial L w s)^2 ∂law N L β

def correlation (m : ℕ) :=
  ∫ z, (radial L w z.1 * radial L w z.2) *
    Real.cos (ψ (normal z.1) - ψ (normal z.2)) ∂pair N L β m

theorem zero_eq : moment β (ctest L w ψ) 0 + moment β (stest L w ψ) 0 = mass L β w := by
  rw [moment_zero,moment_zero,mass,← integral_add
    (FixedCenter.Large.Charge.integrable_of_continuous _ ((ctest L w ψ).continuous.fun_pow 2))
    (FixedCenter.Large.Charge.integrable_of_continuous _ ((stest L w ψ).continuous.fun_pow 2))]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ctest,stest,radial_apply,ContinuousMap.coe_mk,mul_pow,← mul_add,
    Real.cos_sq_add_sin_sq,mul_one]

theorem corr_eq (hm : 0 < m) :
    moment β (ctest L w ψ) m + moment β (stest L w ψ) m = correlation L β w ψ m := by
  have := Stationary.pair_probability N L β hm
  have hi (f : C(Layer N L,ℝ)) : Integrable (fun z => f z.1 * f z.2) (pair N L β m) :=
    FixedCenter.Large.Charge.integrable_of_continuous _
      ((f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd))
  rw [moment_pair β hm,moment_pair β hm,correlation,← integral_add (hi _) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ctest,stest,radial_apply,ContinuousMap.coe_mk,Real.cos_sub]
  ring

theorem phase_jensen (hβ : 0 ≤ β) (hj : 0 < j) (hjm : j ≤ m) (a : ℝ) :
    (m:ℝ)/j * (weight (shift m j) a * correlation L β w ψ j) -
      ((m:ℝ)/j - 1) * (weight 2 a * mass L β w) ≤
    weight 1 a * correlation L β w ψ m := by
  rw [← corr_eq L β w ψ hj,← corr_eq L β w ψ (hj.trans_le hjm),← zero_eq L β w ψ]
  exact jensen hβ _ _ hj hjm a

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end

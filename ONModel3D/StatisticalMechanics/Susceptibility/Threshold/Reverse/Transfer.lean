module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer smallness from the infinite-volume state to its local free
reference. The reading can depend on the index and need not have a
uniform pointwise bound. The limits can be iterated via a curry filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Scaling.Thermal.Detect
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {n : ι → ℕ} {X : ι → Observable}

theorem mean_zero (hν : Row β ν) (hn : Tendsto n l atTop)
    (hX : ∀ᶠ i in l, Measurable (X i) ∧ DependsOn (X i) (box (n i) : Set Site) ∧
      Integrable (X i) ν.toMeasure ∧ MemLp (X i) 2 (freeCube β (n i)).toMeasure)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, (∫ σ, X i σ ^ 2 ∂(freeCube β (n i)).toMeasure) ≤ B)
    (ht : Tendsto (fun i => ∫ σ, |X i σ| ∂ν.toMeasure) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, |X i σ| ∂(freeCube β (n i)).toMeasure) l (𝓝 0) := by
  obtain ⟨γ,c,C,hγ,_,hc,_,hrev⟩ := reverseMoment Planar.Current.bounded_twist
  obtain ⟨B,hB⟩ := hb
  have hdec := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_rpow_atTop hγ).const_mul_atTop hc))).const_mul C
  rw [mul_zero] at hdec
  have hdec' := hdec.sqrt.const_mul (Real.sqrt B)
  rw [Real.sqrt_zero,mul_zero] at hdec'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hdec'.eventually_lt_const (half_pos hε))).exists
  have hε' := mul_pos (half_pos hε) (Real.exp_pos (-H))
  filter_upwards [hn.eventually hrev,hX,hB,ht.eventually_le_const hε'] with i hi hx hb' hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hr := (hi β ν hν).abs_le hH (half_pos hε) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hu
  refine hr.trans_lt ((add_lt_add_of_le_of_lt le_rfl
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _)).trans_lt h)).trans_eq ?_)
  exact add_halves ε

/-- A fourth-moment bound in the free reference suffices for transferring
the second moment. No estimate on a likelihood ratio in L² is used. -/
theorem square_zero (hν : Row β ν) (hn : Tendsto n l atTop)
    (hX : ∀ᶠ i in l, Measurable (X i) ∧ DependsOn (X i) (box (n i) : Set Site) ∧
      Integrable (fun σ => X i σ ^ 2) ν.toMeasure ∧
      Integrable (fun σ => X i σ ^ 4) (freeCube β (n i)).toMeasure)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, (∫ σ, X i σ ^ 4 ∂(freeCube β (n i)).toMeasure) ≤ B)
    (ht : Tendsto (fun i => ∫ σ, X i σ ^ 2 ∂ν.toMeasure) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, X i σ ^ 2 ∂(freeCube β (n i)).toMeasure) l (𝓝 0) := by
  have he (i : ι) (σ) : |X i σ ^ 2| = X i σ ^ 2 := abs_of_nonneg (sq_nonneg _)
  have hu (i : ι) (σ) : (X i σ ^ 2) ^ 2 = X i σ ^ 4 := by ring
  have hi : ∀ᶠ i in l, Measurable (fun σ => X i σ ^ 2) ∧
      DependsOn (fun σ => X i σ ^ 2) (box (n i) : Set Site) ∧
      Integrable (fun σ => X i σ ^ 2) ν.toMeasure ∧
      MemLp (fun σ => X i σ ^ 2) 2 (freeCube β (n i)).toMeasure := by
    filter_upwards [hX] with i hx
    refine ⟨hx.1.pow_const _,fun _ _ h => congrArg (· ^ 2) (hx.2.1 h),hx.2.2.1,?_⟩
    rw [memLp_two_iff_integrable_sq (hx.1.pow_const 2).aestronglyMeasurable]
    simpa only [hu] using hx.2.2.2
  simpa only [he] using mean_zero (X := fun i σ => X i σ ^ 2) hν hn hi
    (by simpa only [hu] using hb) (by simpa only [he] using ht)

/-- Interpolate the transferred square against twice the remaining
power. At k = 2, both high-moment inputs use only order four. -/
theorem integral_zero {k : ℕ}
    (hν : Row β ν) (hn : Tendsto n l atTop)
    (hX : ∀ᶠ i in l, Measurable (X i) ∧ DependsOn (X i) (box (n i) : Set Site) ∧
      Integrable (fun σ => X i σ ^ 2) ν.toMeasure ∧
      Integrable (fun σ => X i σ ^ 4) (freeCube β (n i)).toMeasure ∧
      Integrable (fun σ => X i σ ^ 2) (freeCube β (n i)).toMeasure ∧
      Integrable (fun σ => |X i σ| ^ (k*2)) (freeCube β (n i)).toMeasure)
    (hb : ∃ B : ℝ, ∀ᶠ i in l, (∫ σ, X i σ ^ 4 ∂(freeCube β (n i)).toMeasure) ≤ B)
    (hc : ∃ C : ℝ, ∀ᶠ i in l, (∫ σ, |X i σ|^(k*2) ∂(freeCube β (n i)).toMeasure) ≤ C)
    (ht : Tendsto (fun i => ∫ σ, X i σ ^ 2 ∂ν.toMeasure) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, |X i σ| ^ (k+1) ∂(freeCube β (n i)).toMeasure) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc
  have hu := square_zero hν hn (hX.mono fun _ h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) hb ht
  have hv := hu.sqrt.const_mul (Real.sqrt C)
  rw [Real.sqrt_zero,mul_zero] at hv
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => by positivity) ?_ hv
  filter_upwards [hX,hC] with i hi h
  have hr := OrderedPhase.Wick.abs_integral_mul_le_sqrt
    (ρ := (freeCube β (n i)).toMeasure) (f := fun σ => |X i σ| ^ k) (g := fun σ => |X i σ|)
    (by simpa only [pow_mul] using hi.2.2.2.2.2)
    (by simpa only [sq_abs] using hi.2.2.2.2.1)
  simp only [← pow_mul,← pow_succ,sq_abs] at hr
  exact (le_abs_self _).trans (hr.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse
end

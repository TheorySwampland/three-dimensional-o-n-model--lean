module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Array

/-! Domination of an inserted subreading gives a lattice proof that
a real subtraction coefficient may be clipped to the unit interval.
No sign assumption on a limiting radial expansion is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell (mirror flip_bounded)
open Wall (Observable)
open NonGaussian (betaChi)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {X W : Observable} {r : ℕ}

def clip (c : ℝ) : ℝ := max 0 (min 1 c)

theorem clip_mem (c : ℝ) : clip c ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem product_le {x y z w c : ℝ} (hz : 0 ≤ z) (hx : z ≤ x)
    (hw : 0 ≤ w) (hy : w ≤ y) :
    (z - clip c*x) * (w - clip c*y) ≤ (z - c*x) * (w - c*y) := by
  have hx' := hz.trans hx
  have hy' := hw.trans hy
  unfold clip
  rcases le_total c 0 with hc | hc
  · rw [min_eq_right (hc.trans zero_le_one),max_eq_left hc,zero_mul,zero_mul,sub_zero,sub_zero]
    exact mul_le_mul (by linarith only [mul_nonpos_of_nonpos_of_nonneg hc hx'])
      (by linarith only [mul_nonpos_of_nonpos_of_nonneg hc hy']) hw
      (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hc hx').trans hz))
  rcases le_total c 1 with hc' | hc'
  · rw [min_eq_right hc',max_eq_right hc]
  · rw [min_eq_left hc',max_eq_right zero_le_one,one_mul,one_mul,
      ← neg_mul_neg,neg_sub,neg_sub,← neg_mul_neg (z-c*x),neg_sub,neg_sub]
    exact mul_le_mul (sub_le_sub (le_mul_of_one_le_left hx' hc') le_rfl)
      (sub_le_sub (le_mul_of_one_le_left hy' hc') le_rfl) (sub_nonneg.mpr hy)
      (sub_nonneg.mpr (hx.trans (le_mul_of_one_le_left hx' hc')))

theorem Portion.clip_le (hw : Portion X r W) (c : ℝ) (k : ℕ) :
    valueAt X W (clip c) r k ≤ valueAt X W c r k := by
  let ν := XY.freeState betaChi
  let h : ℤ := 2 * (distance r k : ℤ)
  let F (a : ℝ) := W - a • X
  have hi (a : ℝ) : Integrable
      (fun σ => F a σ * F a (σ ∘ axisReflection 2 h)) ν.toMeasure := by
    have hb : IsBoundedObservable (F a) := .of_continuous (F a).continuous
    exact (hb.mul (flip_bounded hb 2 h)).integrable ν
  exact Real.sqrt_le_sqrt (integral_mono (hi (clip c)) (hi c) fun σ =>
    product_le (c := c) (hw.nonneg σ) (hw.le σ) (hw.nonneg _) (hw.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

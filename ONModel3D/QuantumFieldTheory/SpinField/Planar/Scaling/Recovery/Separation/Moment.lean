module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Form

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Smeared

/-! # Exponential moments on the whole realizing sequence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Current.Lattice.Layer (Loaded mesh mesh_pos load load_loaded window_finite
  plane smeared_plane)
open NonGaussian.Bridge.Prediction (coord)

theorem exponential_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (f : SpinTest 2)
    (hf : HasCompactSupport ⇑f) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      Integrable (fun σ => Real.exp (p * |(z (a i)).val * S (a i) σ f|)) ν.toMeasure ∧
        (∫ σ, Real.exp (p * |(z (a i)).val * S (a i) σ f|) ∂ν.toMeasure) ≤ C := by
  obtain ⟨B, R, hB, hl⟩ := load_loaded z f hf
  obtain ⟨C, hC, hc⟩ := form_bound hν hS ha h hμ (B := 2 * p * B) (by positivity) R
  refine ⟨2 * Real.exp (C / 4), by positivity, ?_⟩
  filter_upwards [hc] with i hi
  set t := a i
  have ht : ∀ Y w, Loaded z t (2*p*B) R w → spinForm ν Y (fun x => |w x|) ≤ C := hi
  let Y := (window_finite t R).toFinset
  have hY (x : Site) (c : Fin 2) (hx : load z t f x c ≠ 0) : x ∈ Y :=
    (window_finite t R).mem_toFinset.mpr ((hl t c).support x hx)
  let X (c : Fin 2) (σ : SpinConfiguration 2) : ℝ := ∑ x ∈ Y, load z t f x c * (σ x).val c
  have hX (c : Fin 2) : Continuous (X c) := by
    refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
    exact (EuclideanSpace.proj c).continuous.comp (continuous_apply x).subtypeVal
  have he (σ : SpinConfiguration 2) : (z t).val * S t σ f = X 0 σ + X 1 σ := by
    rw [smeared_plane hS t f Y hY, plane]
    change (∑ x : ↥Y, ∑ c, load z t f x.val c * (σ x.val).val c) = _
    rw [Finset.sum_coe_sort Y fun x => ∑ c, load z t f x c * (σ x).val c]
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib, X]
  have hi {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (s : ℝ) (hs : |s| = 2 * p) (c : Fin 2) :
      (∫ σ, Real.exp (s * X c σ) ∂ν.toMeasure) ≤ Real.exp (C / 4) := by
    have hw : Loaded z t (2 * p * B) R fun x => s * load z t f x c := by
      constructor
      · intro x
        rw [abs_mul, hs]
        exact (mul_le_mul_of_nonneg_left ((hl t c).bound x)
          (by positivity : 0 ≤ 2 * p)).trans_eq (by ring)
      · exact fun x hx => (hl t c).support x (right_ne_zero_of_mul hx)
    have hq := (Mesh.input_of_free hν).pressure c Y fun x => s * load z t f x c
    simp only [X, Finset.mul_sum, ← mul_assoc]
    refine hq.trans (Real.exp_le_exp.mpr ?_)
    have hn : 2 * (((2 : ℕ+) : ℕ) : ℝ) = 4 := by norm_num
    rw [hn]
    exact div_le_div_of_nonneg_right (ht Y _ hw) (by norm_num)
  have hE (s : ℝ) (c : Fin 2) : Integrable (fun σ => Real.exp (s * X c σ)) ν.toMeasure :=
    hi (Real.continuous_exp.comp (continuous_const.mul (hX c)))
  have hm : Continuous fun σ : SpinConfiguration 2 => Real.exp (p * |X 0 σ + X 1 σ|) :=
    Real.continuous_exp.comp (continuous_const.mul ((hX 0).add (hX 1)).abs)
  simp only [he]
  refine ⟨hi hm, ?_⟩
  have hu := integral_mono (hi hm) ((((hE (2 * p) 0).add (hE (-(2 * p)) 0)).add
    ((hE (2 * p) 1).add (hE (-(2 * p)) 1))).const_mul (1 / 2 : ℝ))
    fun σ => Current.Lattice.Layer.exp_abs_le p (X 0 σ) (X 1 σ) hp.le
  refine hu.trans ?_
  have e₁ := integral_add (hE (2 * p) 0) (hE (-(2 * p)) 0)
  have e₂ := integral_add (hE (2 * p) 1) (hE (-(2 * p)) 1)
  have e₃ := integral_add ((hE (2 * p) 0).add (hE (-(2 * p)) 0))
    ((hE (2 * p) 1).add (hE (-(2 * p)) 1))
  simp only [Pi.add_apply] at e₃ ⊢
  rw [integral_const_mul, e₃, e₁, e₂]
  have h₂ : |2 * p| = 2 * p := abs_of_pos (by positivity)
  have h₃ : |-(2 * p)| = 2 * p := by rw [abs_neg, h₂]
  linarith [hb _ h₂ 0, hb _ h₃ 0, hb _ h₂ 1, hb _ h₃ 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end

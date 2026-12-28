module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Exponential

/-!
# Dimension-independent compression at small measurement strength
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J : Type} [Fintype J] {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Table I} {C d : ℝ}

def overlap (S : Ω → Table I) (p : Ω × Ω) : ℝ := S p.1 ⬝ᵥ S p.2

def residual (μ : Measure Ω) (S U : Ω → Table I) :=
  ∫ p, (overlap S p - overlap U p)^2 ∂μ.prod μ

def second (μ : Measure Ω) (S : Ω → Table I) :=
  ∫ p, (cross S S p)^2 ∂μ.prod μ

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] in
theorem continuous_overlap (hS : Continuous S) : Continuous (overlap S) := by
  unfold overlap dotProduct
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hS.comp continuous_fst)).mul
      ((continuous_apply i).comp (hS.comp continuous_snd))

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] in
theorem continuous_cross (hS : Continuous S) : Continuous (cross S S) :=
  (continuous_overlap hS).rexp

theorem integrable_cross (hS : Continuous S) : Integrable (cross S S) (μ.prod μ) :=
  (continuous_cross hS).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] in
theorem double_cross (S : Ω → Table I) (p : Ω × Ω) :
    cross (fun x => Real.sqrt 2 • S x) (fun x => Real.sqrt 2 • S x) p = (cross S S p)^2 := by
  unfold cross
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Real.mul_self_sqrt (by norm_num),two_mul,Real.exp_add,sq]

namespace Frame

variable (A : Frame I J)

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] in
theorem continuous_project (hS : Continuous S) : Continuous (A.project S) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun x => ∑ j, A.proj i j * S x j)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hS)

theorem second_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hS : Continuous S) :
    second μ (A.project S) ≤ second μ S := by
  have ht : Continuous (fun x => Real.sqrt 2 • S x) := by
    exact hS.const_smul (Real.sqrt 2)
  have he : A.project (fun x => Real.sqrt 2 • S x) =
      fun x => Real.sqrt 2 • A.project S x := by
    funext x
    unfold project
    rw [mulVec_smul]
  have h := A.cross_le ht.measurable (integrable_cross (μ := μ) ht)
    (integrable_cross (A.continuous_project ht))
  simpa only [he,double_cross,second] using h

theorem fit_of_residual (hS : Continuous S) (hd : 0 < d) (hC : 0 ≤ C)
    (hc : second μ S ≤ C)
    (hr : residual μ S (A.project S) ≤ (d^2/(C+1))^2) :
    Fit μ S (A.project S) d := by
  have hp := A.continuous_project hS
  refine A.fit_of_gap hS.measurable hd.le (integrable_cross hS) (integrable_cross hp) ?_
  have hi : Integrable (fun p => (overlap S p-overlap (A.project S) p)^2) (μ.prod μ) :=
    (((continuous_overlap hS).sub (continuous_overlap hp)).pow 2)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx : Integrable (fun p => (cross S S p)^2) (μ.prod μ) :=
    ((continuous_cross hS).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hy : Integrable (fun p => (cross (A.project S) (A.project S) p)^2) (μ.prod μ) :=
    ((continuous_cross hp).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (integral_exp_diff (X := overlap S) (Y := overlap (A.project S))
    (by positivity : 0 < d^2/(C+1)) hi hx hy hr hc ((A.second_le μ hS).trans hc)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end

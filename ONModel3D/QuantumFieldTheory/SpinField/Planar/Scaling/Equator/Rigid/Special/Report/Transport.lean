module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Chain.Frame

/-! A finite linear expansion of transformed scores may be taken
under the posterior and under the centering of every slot. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Stress Stress.Fixed.Construction.Posterior
open Stress.Shear.Net.Law (Table)

variable {I : Type} [Fintype I] {μ : FieldLaw 2}
    {T U : Table I} {c B : ℝ} {n : ℕ}
    {θ : Field 2 ≃ᵐ Field 2} {Q : Tensor}
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (hs : ∀ i j ω, T.S (i,j) (θ ω) = U.S (i,j) ω)
    (hv : ∀ i b j ω, T.V i b j (θ ω) = ∑ d, frame Q b d * U.V i d j ω)
    (y : I × Fin 2 → ℝ)

include hs hθ in
theorem posterior_frame {J : Type} [Fintype J] (a : J → ℝ)
    (X : Field 2 → ℝ) (Y : J → Field 2 → ℝ)
    (hi : ∀ j, Integrable (fun ω => Y j ω * likelihood U.S y ω) μ.toMeasure)
    (he : ∀ ω, X (θ ω) = ∑ j, a j * Y j ω) :
    posterior μ T.S y X = ∑ j, a j * posterior μ U.S y (Y j) := by
  have hl (ω) : likelihood T.S y (θ ω) = likelihood U.S y ω := by
    simp only [likelihood,Fintype.sum_prod_type,hs]
  unfold posterior
  rw [← hθ.integral_comp' (fun ω => X ω * likelihood T.S y ω),
    ← hθ.integral_comp' (likelihood T.S y)]
  simp only [hl,he,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (a j)),Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,mul_div_assoc]

omit [Fintype I] in
include hs hv in
theorem score_frame (i : I) (b : Axis) (ω : Field 2) :
    score T.S T.V y i b (θ ω) = ∑ d, frame Q b d * score U.S U.V y i d ω := by
  simp only [score,hs,hv,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hs hv hθ in
theorem center_frame (h : U.Valid μ c B) (i : I) (b : Axis) (ω : Field 2) :
    centered μ T y i b (θ ω) = ∑ d, frame Q b d * centered μ U y i d ω := by
  simp only [centered,dev,score_frame hs hv,posterior_frame hθ hs y
    (frame Q b) _ (score U.S U.V y i) (score_integrable y h i) (score_frame hs hv y i b),
    mul_sub,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Cost

/-!
# Energy of the difference between the full and compressed numerators
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {J : Type} [Fintype J] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → Table I} {F : Ω → ℝ}

namespace Frame

variable (A : Frame I J)

theorem dot_project (v w : Table I) :
    A.proj *ᵥ v ⬝ᵥ A.proj *ᵥ w = v ⬝ᵥ A.proj *ᵥ w := by
  have hh := dot_pull A.proj v (A.proj *ᵥ w)
  rw [A.symmetric,mulVec_mulVec,A.proj_sq] at hh
  exact hh.symm

omit [MeasurableSpace Ω] in
theorem cross_right (S : Ω → Table I) :
    cross S (A.project S) = cross (A.project S) (A.project S) := by
  funext p
  simp only [cross,project,A.dot_project]

omit [MeasurableSpace Ω] in
theorem cross_left (S : Ω → Table I) :
    cross (A.project S) S = cross (A.project S) (A.project S) := by
  funext p
  unfold cross project
  rw [dotProduct_comm, dotProduct_comm (A.proj *ᵥ S p.1) (A.proj *ᵥ S p.2),A.dot_project]

theorem gap_identity (hS : Measurable S) (hF : Test F 1)
    (hc : Integrable (cross S S) (μ.prod μ))
    (hp : Integrable (cross (A.project S) (A.project S)) (μ.prod μ)) :
    let D := numerator μ S F - numerator μ (A.project S) F
    Integrable (fun z => D z ^ 2) (law I) ∧
      Flow.energy (law I) D =
        ∫ p, source F F p * (cross S S p - cross (A.project S) (A.project S) p) ∂μ.prod μ := by
  let U := A.project S
  let G := numerator μ S F
  let H := numerator μ U F
  have hU : Measurable U := A.measurable_project hS
  have h₁ := pair_identity hS hS hc hF hF
  have h₂ := pair_identity hS hU (show Integrable (cross S U) (μ.prod μ) by
    unfold U; rw [A.cross_right S]; exact hp) hF hF
  have h₃ := pair_identity hU hS (show Integrable (cross U S) (μ.prod μ) by
    unfold U; rw [A.cross_left S]; exact hp) hF hF
  have h₄ := pair_identity hU hU hp hF hF
  have he (z : Table I) :
      (G-H) z ^ 2 = (G z*G z - G z*H z) - (H z*G z - H z*H z) := by
    rw [Pi.sub_apply]
    ring
  have hi : Integrable (fun z => (G-H) z ^ 2) (law I) := by
    simp_rw [he]
    exact (h₁.1.sub' h₂.1).sub' (h₃.1.sub' h₄.1)
  refine ⟨hi, ?_⟩
  change (∫ z, (G-H) z ^ 2 ∂law I) = ∫ p, source F F p * (cross S S p - cross U U p) ∂μ.prod μ
  simp_rw [he]
  have h₂' : cross S U = cross U U := A.cross_right S
  have h₃' : cross U S = cross U U := A.cross_left S
  unfold G H
  rw [integral_sub (h₁.1.sub' h₂.1) (h₃.1.sub' h₄.1),integral_sub h₁.1 h₂.1,
    integral_sub h₃.1 h₄.1,h₁.2,h₂.2,h₃.2,h₄.2,h₂',h₃',sub_self,sub_zero]
  have hi₁ := integral_cross hc hF hF
  have hi₂ := integral_cross hp hF hF
  rw [← integral_sub hi₁ hi₂]
  simp only [U,mul_sub]

theorem cross_le (hS : Measurable S)
    (hc : Integrable (cross S S) (μ.prod μ))
    (hp : Integrable (cross (A.project S) (A.project S)) (μ.prod μ)) :
    (∫ p, cross (A.project S) (A.project S) p ∂μ.prod μ) ≤ ∫ p, cross S S p ∂μ.prod μ := by
  have hu : Test (fun _ : Ω => (1 : ℝ)) 1 := ⟨measurable_const,fun _ => (abs_one).le⟩
  have he := (A.gap_identity hS hu hc hp).2
  have hn := (Flow.energy_nonneg _ _).trans_eq he
  simpa only [source,one_mul,integral_sub hc hp, sub_nonneg] using hn

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end

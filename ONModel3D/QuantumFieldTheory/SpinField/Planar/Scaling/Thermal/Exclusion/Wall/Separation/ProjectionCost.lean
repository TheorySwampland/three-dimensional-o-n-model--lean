module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Closure

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

/-! The error of a conditional predictor bounds a scalar quadratic
test. Passing the test to the full field controls the distance to a
fixed exterior decision, even for a weakly projected angular test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)

variable {V : Set (Point 2)}

theorem prediction_cost {B : Set Site} {X Z Y : Reading} (hx : Valid X) (hz : Valid Z)
    (hy : Valid Y) (hs : DependsOn Y B) :
    against X Z Y - against X Z Z ≤ 4 * loss vacuum (predictOld B X) Z := by
  let P := predictOld B X
  have hp : Valid P := predictOld_valid B hx
  have ha := test_loss (hp.int vacuum) (hz.int vacuum) hy
  have hb := test_loss (hp.int vacuum) (hz.int vacuum) hx
  have hc := test_loss (hp.int vacuum) (hz.int vacuum) hp
  have hd := test_loss (hp.int vacuum) (hz.int vacuum) hz
  have he : (∫ σ, P σ * P σ ∂vacuum) = ∫ σ, P σ * X σ ∂vacuum := by
    rw [show (∫ σ, P σ * P σ ∂vacuum) = ∫ σ, X σ * P σ ∂vacuum from
      inner_predict hx hp (predictOld_on ..)]
    exact integral_congr_ae (.of_forall fun _ => mul_comm ..)
  simp_rw [against,sub_mul]
  rw [integral_sub ((hx.mul hy).int _) ((hz.mul hy).int _),
    integral_sub ((hx.mul hz).int _) ((hz.mul hz).int _),← inner_predict hx hy hs]
  simp_rw [mul_comm (Z _) (X _)] at hb
  simp_rw [mul_comm (Z _) (P _)] at hc
  change (∫ σ, P σ * Y σ ∂vacuum) - _ - _ ≤ 4 * loss vacuum P Z
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hd).1,he]

theorem field_cost (hy : ProjectsField h l j Y y) (F G : Field 2 →ᵇ ℝ)
    (hg : ∀ ω, G ω ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) :
    ε * (∫ ω, |y ω - G ω| ∂Q.toMeasure) ≤ ε^2/4 + (∫ ω, |y ω - F ω| ∂Q.toMeasure) +
      (∫ ω, (F ω - G ω) * y ω ∂Q.toMeasure) - ∫ ω, (F ω - G ω) * G ω ∂Q.toMeasure := by
  have hi := hy.integrable
  have ha := (F.integrable Q.toMeasure).sub' (G.integrable _)
  have hb := ha.mul_bdd hy.1.aestronglyMeasurable (c := 1) (.of_forall fun ω =>
    (Real.norm_of_nonneg (hy.2.1 ω).1).trans_le (hy.2.1 ω).2)
  have hc := ha.mul_bdd G.continuous.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun ω => (Real.norm_of_nonneg (hg ω).1).trans_le (hg ω).2)
  have hd : Integrable (fun _ : Field 2 => ε^2/4) Q.toMeasure := integrable_const _
  have he := (hi.sub' (F.integrable _)).abs
  have ht := hd.add he
  have hu := ht.add hb
  have hw := integral_mono (((hi.sub' (G.integrable _)).abs).const_mul ε)
    (hu.sub' hc) fun ω => (pointwise ε (y ω) (F ω) (G ω) (abs_le.mpr (by
      have h₁ := hy.2.1 ω
      have h₂ := hg ω
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]))).trans_eq (by
        simp only [Pi.add_apply]
        ring)
  rwa [integral_const_mul,integral_sub hu hc,integral_add' ht hb,integral_add' hd he,
    integral_const,probReal_univ,one_smul] at hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

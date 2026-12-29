module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Test.Row.Center

/-! A sign test chosen on the recorded coordinates is a bounded scalar
reading of the negative window and the record together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror

open Finset Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (face_le)
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow)
open Test (sign)

local notation "Ω" => SpinConfiguration 2
local notation "ambient" => (MeasurableSpace.pi : MeasurableSpace Ω)

variable {ι : Type*} [Fintype ι] {ν : ProbabilityMeasure Ω} {J : MeasurableSpace Ω}
    {p : Site} {h n : ℕ} {A : Ω → ι → ℝ} {δ : ℝ}

theorem finite_tests (hν : IsFreeBoundaryState betaChi ν)
    (hJ : J ≤ lower) (hA : Measurable[J] A) (hprob : ∀ ω, ProbabilityRow (A ω)) :
    let _ : MeasurableSpace Ω := ambient
    (∀ F : Ω → ℝ, Measurable[J ⊔ report p h n] F → (∀ ω, |F ω| ≤ 1) →
      (∫ ω, covariance ν.toMeasure (report p h n) F ω ∂ν.toMeasure) ≤ δ^2) →
    let ρ := predictedRow ν.toMeasure (finiteFace n) A
    ∀ f : Ω → ι → Bool, Measurable[report p h n] f →
      (∫ ω, (∑ i, (ρ ω i-predictedRow ν.toMeasure (report p h n) ρ ω i) * sign (f ω i))^2
        ∂ν.toMeasure) ≤ δ^2 := by
  let : MeasurableSpace Ω := ambient
  let μ : Measure[ambient] Ω := ν.toMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ν.toMeasure)
  let Z := report p h n
  let X := finiteFace n
  let : MeasurableSpace Ω := ambient
  let ρ := predictedRow μ X A
  dsimp only
  intro hcov f hf
  let F (ω : Ω) := ∑ i, A ω i * sign (f ω i)
  have hZX : Z ≤ X := report_le_finite p h n
  have hX := (finite_le_face n).trans face_le
  have hZ := hZX.trans hX
  have hAm (i : ι) : Measurable[J] (fun ω => A ω i) := (measurable_pi_apply i).comp hA
  have hfm (i : ι) : Measurable[Z] (fun ω => sign (f ω i)) :=
    (measurable_of_countable sign).comp ((measurable_pi_apply i).comp hf)
  have hF : Measurable[J ⊔ Z] F := Finset.measurable_fun_sum _ fun i _ =>
    ((hAm i).mono le_sup_left le_rfl).mul ((hfm i).mono le_sup_right le_rfl)
  have hsign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  have hb (ω : Ω) : |F ω| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simpa only [abs_mul,hsign,mul_one,abs_of_nonneg ((hprob ω).1 _)] using (hprob ω).2
  have hAi (i : ι) : Integrable (fun ω => A ω i) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ))
      ((hAm i).mono (hJ.trans lower_le) le_rfl).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg ((hprob ω).1 i),← (hprob ω).2]
    exact Finset.single_le_sum (fun j _ => (hprob ω).1 j) (Finset.mem_univ i)
  have hprod (i : ι) : Integrable (fun ω => A ω i * sign (f ω i)) μ := by
    have hm : Measurable (fun ω => A ω i * sign (f ω i)) :=
      ((hAm i).mono (hJ.trans lower_le) le_rfl).mul ((hfm i).mono hZ le_rfl)
    refine Integrable.mono' (hAi i).abs hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_mul,hsign,mul_one]
  have reads {M : MeasurableSpace Ω} (hM : Z ≤ M) :
      μ[F | M] =ᵐ[μ] fun ω => ∑ i, μ[(fun υ => A υ i) | M] ω * sign (f ω i) := by
    have he : (∑ i, fun ω => A ω i * sign (f ω i)) = F := by
      funext ω
      simp only [F,Finset.sum_apply]
    have hs : μ[F | M] =ᵐ[μ] fun ω => ∑ i, μ[(fun ω => A ω i * sign (f ω i)) | M] ω := by
      rw [← he]
      filter_upwards [condExp_finsetSum (s := (univ : Finset ι))
        (f := fun i ω => A ω i * sign (f ω i)) (fun i _ => hprod i) M] with ω hw
      simpa only [Finset.sum_apply] using hw
    refine hs.trans ?_
    have hterm (i : ι) : μ[(fun ω => A ω i * sign (f ω i)) | M] =ᵐ[μ]
        fun ω => μ[(fun υ => A υ i) | M] ω * sign (f ω i) :=
      condExp_mul_of_stronglyMeasurable_right ((hfm i).mono hM le_rfl).stronglyMeasurable
        (hprod i) (hAi i)
    filter_upwards [ae_all_iff.mpr hterm] with ω hw
    exact sum_congr rfl fun i _ => hw i
  have htower (i : ι) : (fun ω => predictedRow μ Z ρ ω i) =ᵐ[μ] fun ω =>
      predictedRow μ Z A ω i := condExp_condExp_of_le hZX hX
  calc
    _ = ∫ ω, (μ[F | X] ω - μ[F | Z] ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [reads hZX,reads (show Z ≤ Z from le_rfl),ae_all_iff.mpr htower]
        with ω hx hz ht
      rw [hx,hz,← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [ht i,sub_mul]
        rfl
    _ ≤ ∫ ω, covariance μ Z F ω ∂μ := finite hν hJ hF hb
    _ ≤ _ := hcov F hF hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Mirror
end

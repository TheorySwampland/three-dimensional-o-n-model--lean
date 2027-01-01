module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Difference

/-! Test the thin conditional forecast against any bounded exterior field, then replace its source at the cost of one mean absolute error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

variable [Fintype I] (hy : ∀ i, Test (Y i) 1) (hn : ∀ i σ, 0 ≤ Y i σ)
    (ht : ∀ σ, ∑ i, Y i σ = 1) {M Z : Observable}


include hy hn ht in
theorem value_test {f : I → ℝ} (hf : ∀ i, |f i| ≤ C) : Test (value Y f) C := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (hy i).1.mul_const (f i)),fun σ => ?_⟩
  unfold value
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => Y i σ * C)
    fun i _ => ?_).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (hn i σ)]
    exact mul_le_mul_of_nonneg_left (hf i) (hn i σ)
  rw [← sum_mul,ht,one_mul]

include hy hn ht in
theorem tested {S T : Set Site} {d : ℝ} (he : Transfer.Estimate ν Y S T d)
    (hg : Test G C) (hc : 0 < C) (hs : DependsOn G S)
    (hz : Test Z 1) (hl : DependsOn Z Tᶜ) :
    |∫ σ, (G σ - value Y (forecast ν Y G) σ) * Z σ ∂ν.toMeasure| ≤ C*d := by
  have hf := fluctuation_test ν hy hn hg hc
  have h := he (fluctuation ν Y G C) (fun _ => Z) hf (fun _ => hz)
    (fun _ _ _ ha => by simp only [fluctuation,hs ha]) (fun _ => hl)
    (fluctuation_zero ν hy hn hg)
  rw [← integral_finsetSum _ (fun i _ => (((hy i).mul (hf i)).mul hz).integrable _)] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hc.le)
  rw [← abs_of_pos hc,← abs_mul,← integral_const_mul]
  refine congrArg abs (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [value,fluctuation,← sum_mul,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,
    ht,one_mul,abs_of_pos hc]
  field_simp

include hy hn ht in
theorem tested_change {S T : Set Site} {d : ℝ} (he : Transfer.Estimate ν Y S T d)
    (hg : Test G C) (hc : 0 < C) (hs : DependsOn G S)
    (hz : Test Z 1) (hl : DependsOn Z Tᶜ) (hm : Test M D) (hd : 0 < D) :
    |∫ σ, (G σ - value Y (forecast ν Y M) σ) * Z σ ∂ν.toMeasure| ≤
      C*d + ∫ σ, |G σ - M σ| ∂ν.toMeasure := by
  have hv := value_test hy hn ht (forecast_bound ν hy hn hg hc)
  have hw := value_test hy hn ht (forecast_bound ν hy hn hm hd)
  have hu {X W : Observable} {a b : ℝ} (hx : Test X a) (hw : Test W b) :
      Integrable (fun σ => (X σ - W σ) * Z σ) ν.toMeasure :=
    ((hx.integrable _).sub (hw.integrable _)).mul_bdd hz.1.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hz.2 σ)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add (tested hy hn ht he hg hc hs hz hl) (change hy hn ht hg hm ν hz)))
  rw [← integral_add (hu hg hv) (hu hv hw)]
  refine congrArg abs (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [← add_mul,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Placed

/-! Conditioning on a common finite report contracts the mean absolute error between two source fields. -/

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


include hy hn in
omit [Fintype I] in
theorem difference (hg : Test G C) (hm : Test M D) (ν : ProbabilityMeasure Ω) (i : I) :
    (∫ σ, Y i σ ∂ν.toMeasure) * |forecast ν Y G i - forecast ν Y M i| ≤
      ∫ σ, Y i σ * |G σ - M σ| ∂ν.toMeasure := by
  have hh : 0 ≤ (∫ σ, Y i σ ∂ν.toMeasure) := integral_nonneg (hn i)
  rw [← abs_of_nonneg hh,← abs_mul,mul_sub,weighted ν hy hn hg i,weighted ν hy hn hm i,
    ← integral_sub (((hy i).mul hg).integrable _) (((hy i).mul hm).integrable _)]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (hn i σ)]

include hy hn ht in
theorem difference_sum (hg : Test G C) (hm : Test M D) (ν : ProbabilityMeasure Ω) :
    ∑ i, (∫ σ, Y i σ ∂ν.toMeasure) * |forecast ν Y G i - forecast ν Y M i| ≤
      ∫ σ, |G σ - M σ| ∂ν.toMeasure := by
  refine (sum_le_sum fun i _ => difference hy hn hg hm ν i).trans_eq ?_
  have hu : Test (fun σ => |G σ - M σ|) (C+D) := by
    refine ⟨(hg.1.sub hm.1).abs,fun σ => ?_⟩
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hg.2 σ) (hm.2 σ))
  rw [← integral_finsetSum _ (fun i _ => ((hy i).mul hu).integrable _)]
  simp only [← sum_mul,ht,one_mul]

include hy hn ht in
theorem change (hg : Test G C) (hm : Test M D) (ν : ProbabilityMeasure Ω)
    (hz : Test Z 1) :
    |∫ σ, (value Y (forecast ν Y G) σ - value Y (forecast ν Y M) σ) * Z σ ∂ν.toMeasure| ≤
      ∫ σ, |G σ - M σ| ∂ν.toMeasure := by
  let v := forecast ν Y G - forecast ν Y M
  have hi (i : I) (_ : i ∈ univ) := ((hy i).integrable ν.toMeasure).mul_const (v i)
  have hi' (i : I) (_ : i ∈ univ) := ((hy i).integrable ν.toMeasure).mul_const |v i|
  have hu : Integrable (fun σ => ∑ i, Y i σ * v i) ν.toMeasure := integrable_finsetSum _ hi
  have he : ∀ σ, value Y (forecast ν Y G) σ - value Y (forecast ν Y M) σ =
      ∑ i, Y i σ * v i := by
    intro σ
    simp only [value,v,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp_rw [he]
  refine abs_integral_le_integral_abs.trans (le_trans (integral_mono
    (hu.mul_bdd hz.1.aestronglyMeasurable (c := 1)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hz.2 σ)).abs
    (integrable_finsetSum _ hi') ?_) ?_)
  · intro σ
    simp only [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hz.2 σ)).trans
      ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_))
    rw [abs_mul,abs_of_nonneg (hn i σ)]
  rw [integral_finsetSum _ hi']
  simp only [integral_mul_const]
  exact difference_sum hy hn ht hg hm ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end

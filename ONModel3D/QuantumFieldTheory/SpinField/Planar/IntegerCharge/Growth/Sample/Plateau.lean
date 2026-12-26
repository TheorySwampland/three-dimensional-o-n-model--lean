module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Reduction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A fixed nonnegative test covers the enlarged boxes on the chosen
mesh. The deficit is measured at their shifted scale, but the lattice
field keeps the normalization of the original scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Mesh Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Scaling (LatticeFamily)
open Harmonic.Magnetic (mesh)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : History.State} {η : ℝ} {E : Set ℕ}
    {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Restrict the nonnegative expansion to the actual box, independently
of the radius appearing in the field normalization. -/
private theorem finite_box (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily}
    (hF : IsNormalized ν F) (v R : ℕ) {f : RealTest} (hf : ∀ x, 0 ≤ f x)
    (hone : ∀ x ∈ box R, f (latticePoint (mesh v).val x) = 1) :
    boxDeficit ν R / ((↑(2^v : ℕ) : ℝ)^3 * boxSum ν (2^v))^2 ≤
      -fourthCumulant (ν.map (F (mesh v))) (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f) := by
  have h := input_of_free hν
  have hg := h.positive.twoPoint_nonneg
  have hp := amplitude_pos hg (meshRadius_pos (mesh v))
  have hc (x : Site) : 0 ≤ sampleCoeff ν (mesh v) f x := mul_nonneg hp.le (hf _)
  have hs := (h.hasSum_cumulant hF (Harmonic.Magnetic.fine v) (fun _ => f)).neg
  have hle := hs.summable.sum_le_tsum (Finset.univ.map (tupleEmbedding 4 (box R)))
    (fun x _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Finset.prod_nonneg fun _ _ => hc _) (latticeCumulant_nonpos_of_free hν x)))
  rw [hs.tsum_eq,Finset.sum_map] at hle
  have he (x : ↥(box R)) : sampleCoeff ν (mesh v) f x.val = amplitude ν (2^v) := by
    rw [sampleCoeff,Harmonic.Magnetic.radius,hone _ x.property,mul_one]
  refine le_trans (le_of_eq ?_) hle
  rw [div_eq_mul_inv,← inv_pow,Threshold.boxSum_eq,
    inv_eq_of_mul_eq_one_left (amplitude_sq_mul hg (n := 2^v) (by positivity)),
    ← pow_mul,mul_comm,boxDeficit_eq_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = -((∏ i, sampleCoeff ν (mesh v) f (x i).val) * latticeCumulant ν _)
  simp only [he,Fin.prod_const,mul_neg]
  rfl

private theorem fixed_test (hν : IsFreeBoundaryState betaChi ν) {F : LatticeFamily}
    (hF : IsNormalized ν F) (j k : ℕ) (hk : 0 < k) :
    ∃ f : RealTest, (∀ x, 0 ≤ f x) ∧ ∀ v : ℕ,
      Long.Profile.deficitAt ν k (v+j) ≤ 8/3 *
        -fourthCumulant (ν.map (F (mesh v))) (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f) := by
  let r := (k:ℝ) * 2^j
  let b : ContDiffBump (0 : Point 2) := ⟨r,r+1,by unfold r; positivity,lt_add_one _⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨f,b.nonneg',fun v => ?_⟩
  have hone (x : Site) (hx : x ∈ box (k*2^(v+j))) : f (latticePoint (mesh v).val x) = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_sample_site]
    refine (mul_le_mul_of_nonneg_left (mem_box_norm.mp hx) (mesh v).property.le).trans_eq ?_
    change ((2:ℝ)^v)⁻¹ * _ = (k:ℝ) * 2^j
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two,pow_add]
    field_simp
  rw [Long.Profile.deficitAt,Long.Margin.quad,Charge.sum_deficit_eq hν,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (finite_box hν hF v _ b.nonneg' hone)) (by norm_num)
  have hp := Threshold.boxSum_pos hν (2^v)
  have hle : (2:ℕ)^v ≤ 2^(v+j) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right v j)
  refine div_le_div_of_nonneg_left (boxDeficit_nonneg hν _) (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) _)
      (Threshold.boxSum_mono hν hle) hp.le (by positivity)) _

/-- A positive deficit on the selected scales rules out diagonal Wick
factorization for this very mesh limit. -/
theorem strict (hr : Length.Rich ν η E) (hν : IsFreeBoundaryState betaChi ν)
    {F : LatticeFamily} (hF : IsNormalized ν F) {v : ℕ → ℕ} (he : ∀ᶠ n in atTop, v n ∈ E)
    (hj : JointMeshLimit ν F (mesh ∘ v) μ M) (hl : IsSpinLimit ν F (mesh ∘ v) μ M W) :
    Strict μ := by
  obtain ⟨j,k,ε,hk,hε,hd⟩ := hr.deficit
  obtain ⟨f,hf,hb⟩ := fixed_test hν hF j k hk
  have hn : ¬ DiagonalWick μ := by
    intro hw
    have ht := (Ratio.tendsto_fourthCumulant hl.convergence
      (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f)).neg.const_mul ((8:ℝ)/3)
    rw [hw f hf,neg_zero,mul_zero] at ht
    exact hε.not_ge (ge_of_tendsto ht (he.mono fun n hn => (hd _ hn).trans (hb (v n))))
  exact fun e hu g hg => (strict_of_not_diagonal hν hF hj hl hn e hu g hg).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

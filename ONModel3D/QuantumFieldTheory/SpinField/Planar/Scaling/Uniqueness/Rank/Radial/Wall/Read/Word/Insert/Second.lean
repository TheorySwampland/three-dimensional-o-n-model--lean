module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.First

/-! For a positive table the two subtracted mixed charges carry
nonnegative angular readings. The retained part is the response of
an ordinary finite magnetic product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Thermal.Infrared
open Critical NonGaussian
open NonGaussian.Dipole (corr)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset

variable {ν : Thermal.Bond.State}

private theorem read_upper (hν : Thermal.Length.Return.Active ν)
    {v : Replica.Word → ℝ} (hv : Replica.Angular ν v) (p r s : Replica.Word) :
    Replica.Compute.response (corr ν) p r s v ≤
      (1/2:ℝ) * (corr ν s * Replica.Compute.pair v p r +
        corr ν r * Replica.Compute.pair v p s) := by
  have hp (q : Replica.Word) : 0 ≤ Replica.Compute.pair (corr ν) p q :=
    div_nonneg (add_nonneg (hν.corr_nonneg _) (hν.corr_nonneg _)) zero_le_two
  change (Replica.Compute.pair v p r * corr ν s + Replica.Compute.pair v p s * corr ν r -
    v r * Replica.Compute.pair (corr ν) p s -
    v s * Replica.Compute.pair (corr ν) p r)/2 ≤ _
  exact (div_le_div_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (hv.nonneg hν s) (hp r))).trans
      (sub_le_self _ (mul_nonneg (hv.nonneg hν r) (hp s)))) zero_le_two).trans_eq (by ring)

theorem second (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) {B A : Replica.Table}
    (hB : B.Positive) (hA : A.Positive) :
    B.second A ν (level ν n) ≤ response ν n (positivePart ν B A) := by
  have h := experiment hν (fun _ => n)
  have ha : Thermal.Length.Return.Active ν := h.active.exists.choose_spec
  have hv : Replica.Angular ν (level ν n) := h.source.exists.choose_spec
  change _ ≤ functional ν n _
  simp only [positivePart,map_sum,map_smul,map_add,smul_eq_mul,cosine_response,
    Replica.Table.second,Replica.Compute.second,LinearMap.sum_apply,LinearMap.smul_apply,mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (read_upper ha hv _ _ _)
    (mul_nonneg (mul_nonneg (hB k) (hA i)) (hA j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end

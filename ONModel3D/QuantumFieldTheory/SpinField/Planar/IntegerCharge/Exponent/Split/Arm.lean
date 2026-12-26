module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Free

/-! The same charge regularity constant works at every dyadic
radius. Use it for the separated marks in the reverse inequality
and for removing the dyadic envelope in the forward inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision Filter
open NonGaussian.Qualification (amplitude site reverse_of_marks separated_free uniform_bound)
open NonGaussian.Long.Range (dyadicWeight_le_weight regular_iff_weight)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {P : Site → ℝ}

theorem arm (h : Magnetic ν S z μ Δ) (hP : Bridge.Arm.IsVisit betaChi P) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, amp ν j ≤ K * P (site j) ∧ P (site j) ≤ K * amp ν j := by
  have hρ : (0 : ℝ) ≤ 11/4 := by norm_num
  have hr : (11/4 : ℝ) < 3 := by norm_num
  obtain ⟨C,hC,hwide⟩ := h.wide
  obtain ⟨b,hb⟩ := ResidencePower.exists_remote h.free
  obtain ⟨m,hm,h₃,_,hg⟩ := NearLeg.exists_order hr 1
  obtain ⟨B,hB,hl⟩ := reverse_of_marks h.free hP hC (σ := 11/4)
    (Eventually.of_forall fun L => ⟨b,m,hb,h₃,hg,
      separated_free h.free hP hb hρ hr (zero_lt_one.trans_le hC) L hm⟩).frequently
  obtain ⟨A,hA,ha⟩ := uniform_bound (a := fun i => P (site i))
    (b := fun i => amp ν i) (fun i => hP.pos _) hB hl
  obtain ⟨D,hD,hd⟩ := NearLeg.visit_bound h.free hP hρ hr
  refine ⟨max A (D*C),hA.trans_le (le_max_left ..),fun j => ⟨?_,?_⟩⟩
  · exact (ha j (hwide j)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (hP.pos _).le)
  · have hw := (dyadicWeight_le_weight (amplitude ν) (11/4) j).trans
      ((regular_iff_weight (by positivity)).mp (hwide j))
    refine ((hd j).trans (mul_le_mul_of_nonneg_left hw hD.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (amp_pos h.free j).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Free

/-! Compare one visit and the charge at the same tilt. On regular
radii the separated marks give the reverse comparison, and positivity
absorbs the finitely many initial radii into the constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian NonGaussian.Threshold NonGaussian.Qualification NonGaussian.Long.Range Filter

variable {ν : State} {P : Site → ℝ} {ρ : ℝ}

theorem reverse (hν : IsFreeBoundaryState betaChi ν) (hP : Bridge.Arm.IsVisit betaChi P)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i) →
      amplitude ν (2^i) ≤ C * P (site i) := by
  obtain ⟨b,hb⟩ := ResidencePower.exists_remote hν
  obtain ⟨m,hm,h₃,_,hg⟩ := NearLeg.exists_order hr 1
  have hC : 1 ≤ (2 : ℝ)^ρ := Real.one_le_rpow (by norm_num) hρ
  obtain ⟨K,hK,h⟩ := reverse_of_marks hν hP hC
    (σ := ρ) (Eventually.of_forall fun B =>
      ⟨b,m,hb,h₃,hg,separated_free hν hP hb hρ hr (zero_lt_one.trans_le hC) B hm⟩).frequently
  exact uniform_bound (a := fun i => P (site i)) (b := fun i => amplitude ν (2^i))
    (T := fun i => Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i))
    (fun i => hP.pos _) hK h

theorem forward (hν : IsFreeBoundaryState betaChi ν) (hP : Bridge.Arm.IsVisit betaChi P)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, P (site i) ≤ C * dyadicWeight (amplitude ν) ρ i :=
  NearLeg.visit_bound hν hP hρ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

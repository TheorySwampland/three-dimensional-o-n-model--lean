module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Leg
import Mathlib.Tactic.Abel

/-! Remove one positive ordinary leg from the copy that receives
the field label. Only an actual unmatched field end gives a term
without a sampled negative label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (Charge evaluation)
open NonGaussian.Bridge.Arm

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

omit [Fintype V] [Fintype E] in
private theorem repeat_field (k : ℕ) :
    charges (List.replicate k (none : Option V)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,charges_cons,ih,endCharge,one_mul]

omit [Fintype V] [Fintype E] in
private theorem repeat_cost (k : ℕ) (F : Option V → ℝ) :
    legSum (List.replicate k none) F = k * F none := by
  simp [legSum,nsmul_eq_mul]

theorem pull (x : V) (L Z : List V) (k : ℕ)
    (hl : Z.length + k = L.length + 1) :
    R.read (evaluation x * labels L / labels Z) ≤
      k * (R.moment x 1 * R.read (labels L / labels Z)) +
      legSum Z (fun z => R.read (evaluation x / evaluation z) *
        R.read (labels L * evaluation z / labels Z)) := by
  let p := evaluation x * labels L / labels Z
  have h := leg R p 1 (some x) (L.map some) (List.replicate k none ++ Z.map some)
    (by simp only [List.length_append,List.length_map,List.length_replicate]; omega)
    (by rw [div_one,endCharge,charges_map,charges_append,repeat_field,charges_map,one_mul])
  rw [read_one,mul_one,legSum_append,repeat_cost,legSum_map] at h
  refine h.trans_eq (congrArg₂ (· + ·) ?_ (legSum_congr fun z _ => ?_))
  · simp only [endCharge,mul_one,one_mul,div_one,Rotor.moment,pow_one]
    rw [mul_comm (R.read _),show p / evaluation x = labels L / labels Z by
      unfold p
      apply Additive.ofMul.injective
      simp only [ofMul_mul,ofMul_div]
      abel]
  · simp only [endCharge,one_mul]
    rw [mul_comm (R.read _)]
    congr 2
    unfold p
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

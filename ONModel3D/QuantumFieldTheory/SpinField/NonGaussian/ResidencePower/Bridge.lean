module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free

/-! Normalize the joint holding-time law by the finite-volume
two-point function. The estimates on separated charges are evaluated
in the full state, so their cost is compared to this finite denominator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge Bridge.Arm
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open Occupation (time time_bound time_measurable SeparatedCharge)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ S E F : Finset Site}
  {D m : ℕ} {ρ B : ℝ}

local notation "g" => freeGraph betaChi_pos.le Λ
local notation "σ" => XY.freeLaw betaChi Λ

theorem marked_of_free (hν : IsFreeBoundaryState betaChi ν)
    (a b : ↥Λ) (ha : a.val = 0) (hs : S ⊆ Λ) (hE : E ⊆ S) (hF : F ⊆ S)
    (hp : 0 < spinTwoPoint σ b.val) (hm : Odd m) (hb : 1 ≤ B)
    (hc : ∀ l : ℕ, 1 ≤ l → l ≤ D → SeparatedCharge ν 0 b.val S m l
      (B * ((l:ℝ)^(-ρ))^m * spinTwoPoint σ b.val)) :
    MarkedTime σ b.val E F S m D ρ B := by
  let r := spinTwoPoint σ b.val
  let μ := Occupation.law g a b
  let P := ENNReal.ofReal r⁻¹ • μ
  have : IsFiniteMeasure P := by
    constructor
    rw [show P = ENNReal.ofReal r⁻¹ • μ from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have read (f : History ↥Λ → ℝ) : (∫ u, f u ∂P) = (∫ u, f u ∂μ) / r := by
    rw [show P = ENNReal.ofReal r⁻¹ • μ from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hmass : P.real Set.univ = 1 := by
    have ht := read (fun _ => 1)
    rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      Occupation.total_real,Occupation.free_total a b ha] at ht
    exact ht.trans (div_self hp.ne')
  let j := retract (Λ := Λ) (show (0:Site) ∈ Λ from ha ▸ a.property)
  have hj (x) (hx : x ∈ S) : (j x).val = x := retract_val _ (hs hx)
  let w := fun x => time (j x)
  have hl : NearLeg.MarkedLaw P w S m D ρ B := by
    refine ⟨fun x _ => time_measurable _,fun x _ => time_bound _,?_,?_⟩
    · intro x _
      refine le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun u => pow_nonneg (time_bound (j x) u).1 m)
        (integrable_const (1:ℝ))
        (Filter.Eventually.of_forall fun u => pow_le_one₀ (time_bound (j x) u).1
          (time_bound (j x) u).2)) ?_
      simpa only [integral_const,hmass,smul_eq_mul,one_mul] using hb
    · intro l h₁ h₂ t ht hd
      have hv (i) : (j (t i)).val = t i := hj _ (ht i)
      have ht' (i) : (j (t i)).val ∈ S := (hv i).symm ▸ ht i
      have hd' : Pairwise fun i k => Dipole.Label.Far l (j (t i)).val (j (t k)).val := by
        intro i k h
        rw [hv,hv]
        exact hd h
      rw [read,div_le_iff₀ hp]
      refine Occupation.free_odd hν a b (fun i => j (t i)) hm ht' hd' ?_ ?_
      · have : 0 < B := zero_lt_one.trans_le hb
        positivity
      · rw [ha]; exact hc _ h₁ h₂
  refine markedTime_of_law hl hmass.le hE hF ?_ ?_
  · intro x hx
    rw [read,Occupation.free_first a b (j x) ha,hj _ hx,first,div_right_comm]
  · intro x hx y hy
    have ht := Occupation.free_second a b (j x) (j y) ha
    rw [hj _ (hE hx),hj _ (hF hy)] at ht
    rw [read,le_div_iff₀ hp,second,sub_mul,div_right_comm,div_mul_cancel₀ _ hp.ne']
    simpa only [mul_comm r,show spinTwoPoint σ b.val = r from rfl,μ,w] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end

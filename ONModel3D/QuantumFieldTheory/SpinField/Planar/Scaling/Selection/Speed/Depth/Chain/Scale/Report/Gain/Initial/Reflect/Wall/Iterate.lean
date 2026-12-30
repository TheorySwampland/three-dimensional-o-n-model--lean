module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear growth of the positive input bound under geometrically contracting steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Eliminate.Wall (Test)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {r s t : ℕ} {ρ β C K D : ℝ}
    {E : Test r →ₗ[ℝ] Test s} {P : Test s →ₗ[ℝ] Test t}

theorem prediction_sup (hr : 0 < r) (X : Test r) (hX : ∀ σ, |X.val σ| ≤ C) :
    prediction X.val r ≤ C := by
  have hi := X.property.1.integrable (freeCube r)
  refine (prediction_le_integral hr X.property.1.1 hi).trans ?_
  exact (integral_mono hi.abs (integrable_const C) hX).trans_eq (by simp)

theorem Transfer.apply_bound (h : Transfer ν s t β K D P) (hs : 0 < s) (hK : 0 ≤ K)
    (X : Test s) (hX : ∀ σ, |X.val σ| ≤ C) (σ : Ω) : |(P X).val σ| ≤ (K+1)*C := by
  have hh := (h.removed X σ).trans (mul_le_mul_of_nonneg_left (prediction_sup hs X hX) hK)
  rw [abs_sub_comm] at hh
  calc
    _ = |(P X).val σ - X.val σ + X.val σ| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hh (hX σ)).trans_eq (by ring))

/-- Push the removal at the first step through the remaining steps.
The tail therefore still acts on an unmodified positive input. -/
theorem Transfer.comp (h : Transfer ν r s ρ C C E) (h' : Transfer ν s t β K D P)
    (hrs : r ≤ s) (hs : 0 < s) (hK : 0 ≤ K) (hβ : 0 ≤ β) :
    Transfer ν r t (β*ρ) (C + K*ρ) (D + (K+1)*C) (P.comp E) := by
  refine ⟨fun X => ?_, fun X σ => ?_, fun X hX σ => ?_⟩
  · rw [mul_assoc]
    exact (h'.step _).trans (mul_le_mul_of_nonneg_left (h.step X) hβ)
  · have hu := (h'.removed (E X) σ).trans (mul_le_mul_of_nonneg_left (h.step X) hK)
    exact (abs_sub_le _ _ _).trans ((add_le_add (h.removed X σ) hu).trans_eq (by ring))
  · let Z := enlarge hrs X
    have hz : |X.val σ - (P Z).val σ| ≤ D * ∫ τ, X.val τ ∂ν.toMeasure := h'.positive Z hX σ
    have hy := h'.apply_bound hs hK (Z-E X) (h.positive X hX) σ
    rw [map_sub,Submodule.coe_sub,Pi.sub_apply] at hy
    exact (abs_sub_le _ _ _).trans ((add_le_add hz hy).trans_eq (by ring))

theorem iterate {B : ℕ} (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hC : 0 ≤ C) (n : ℕ) (hr : 0 < r)
    (h : ∀ i, r ≤ i → B*i ≤ B^n*r → ∃ E, Transfer ν i (B*i) ρ C C E) :
    ∃ P, Transfer ν r (B^n*r) (ρ^n) (2*C) (n*((2*C+1)*C)) P := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,Nat.cast_zero,zero_mul]
    refine ⟨LinearMap.id, ?_, ?_, ?_⟩
    · intro X
      rw [one_mul]
      exact le_rfl
    · intro X σ
      simp only [LinearMap.id_apply,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (prediction_nonneg _ _)
    · intro X _ σ
      simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,pow_succ,Nat.cast_succ,add_mul,one_mul]
    rw [pow_succ,mul_assoc] at h
    have hrs := Nat.le_mul_of_pos_left r hB
    obtain ⟨E,hE⟩ := h r le_rfl (Nat.le_mul_of_pos_left _ (pow_pos hB _))
    obtain ⟨P,hP⟩ := ih (hr.trans_le hrs) (fun i hi => h i (hrs.trans hi))
    have hh := hE.comp hP hrs (hr.trans_le hrs) (by positivity) (by positivity)
    refine ⟨P.comp E,hh.step,fun X σ => ?_,hh.positive⟩
    have hc : C + 2*C*ρ ≤ 2*C := by nlinarith only [hC,hρ']
    exact (hh.removed X σ).trans (mul_le_mul_of_nonneg_right hc (prediction_nonneg _ _))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

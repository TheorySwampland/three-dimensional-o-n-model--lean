module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Toll
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose a fixed multiplier of the cubic width. The quartic terminal ring leaves room for every coarse-stage budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Finset Filter Real
open Chain.Scale.Report.Gain.Trace (window address)
open Chain.Scale.Report.Gain.Joining.Passage.Prediction (charge)
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {m b h j H N T : ℕ} {V : Finset Site} {a c B D : ℝ}

theorem rate (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (m b : ℕ) :
    ∃ T : ℕ, 16 ≤ T ∧ ∀ᶠ j : ℕ in atTop,
      16*((b+1)*(T*j^3)) ≤ Survey.thickness 4 j ∧
      16 ≤ T*j^3 ∧ ∀ u : Site, Survey.thickness 4 j ≤ span m j → ∀ n : ℕ,
        B * exp (-(a * (Survey.thickness 4 j:ℝ))) +
          expense m b (T*j^3) (envelope (Survey.thickness 4 j) (span m j) u) c D n ≤
          exp (-2*(j:ℝ)^3) := by
  let C := 18 * (b:ℝ) * volume m * D
  have hv := volume_nonneg m
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨T,hT⟩ := exists_nat_ge (max (16:ℝ)
    (max (2*((box m).card:ℝ)/c) ((C + 3*width m + 3)/c)))
  obtain ⟨hT,h₁,h₂⟩ := And.imp_right max_le_iff.mp (max_le_iff.mp hT)
  rw [div_le_iff₀ hc,mul_comm (T:ℝ) c] at h₁ h₂
  have hT' : 16 ≤ T := by exact_mod_cast hT
  refine ⟨T,hT',?_⟩
  filter_upwards [eventually_ge_atTop (16*((b+1)*T)),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop).eventually_ge_atTop
      ((B+3)/a)] with j hj hj' h₃
  have hjr : 1 ≤ (j:ℝ) := by exact_mod_cast hj'
  have h₄ : 1 ≤ (j:ℝ)^3 := one_le_pow₀ hjr
  have h₅ : (j:ℝ) ≤ (j:ℝ)^3 := le_self_pow₀ hjr (by decide)
  have hh : Survey.thickness 4 j = j^4 := by rw [Survey.thickness,max_eq_right hj']
  have ht : T ≤ T*j^3 := Nat.le_mul_of_pos_right _ (pow_pos hj' _)
  refine ⟨?_,hT'.trans ht,fun u hu n => ?_⟩
  · rw [hh,show 16*((b+1)*(T*j^3)) = (16*((b+1)*T))*j^3 by ring,pow_succ' j 3]
    exact Nat.mul_le_mul_right _ hj
  have hq := h₁.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hc.le)
  have h₆ : B * exp (-(a * (Survey.thickness 4 j:ℝ))) ≤ exp (-3*(j:ℝ)^3) := by
    have hB' : B ≤ exp B := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right hB' (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,hh,Nat.cast_pow]
    rw [div_le_iff₀ ha] at h₃
    linarith only [mul_le_mul_of_nonneg_right h₃ (pow_nonneg (Nat.cast_nonneg j) 3),
      le_mul_of_one_le_right hB h₄]
  have h₇ : expense m b (T*j^3) (envelope (Survey.thickness 4 j) (span m j) u) c D n ≤
      exp (-3*(j:ℝ)^3) := by
    refine (expense_le hD hq b n _).trans ?_
    have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (envelope_bound u hu) (show 0 ≤ 18*(b:ℝ) by positivity)) hD
    refine (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans ?_
    have he : C ≤ exp C := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    rw [show 18*(b:ℝ)*(volume m*exp (3*width m*(j:ℝ)))*D =
      C*exp (3*width m*(j:ℝ)) by unfold C; ring]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp,Nat.cast_mul,Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_right h₂ (pow_nonneg (Nat.cast_nonneg j) 3),
      le_mul_of_one_le_right hC h₄,
      mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α := ℝ) (width m))]
  refine (add_le_add h₆ h₇).trans ?_
  rw [← two_mul]
  have he : 2 ≤ exp ((j:ℝ)^3) := (by linarith : (2:ℝ) ≤ (j:ℝ)^3 + 1).trans (add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end

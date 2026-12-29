module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Positive room in the lattice return exponent allows both
the transfer moment and the final interpolated saving. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

theorem return_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ δ q : ℝ) (p P : ℕ),
      2 ≤ p ∧ 2 ≤ P ∧ (p:ℝ).HolderConjugate q ∧ 1 ≤ q ∧
      0 < κ ∧ κ < 1/2 ∧ 1+κ ≤ (1+ε)/q ∧ 0 < κ-2*(2+κ)/(P:ℝ) ∧
      0 < δ ∧ δ ≤ 1/16 ∧ 8*δ ≤ (16:ℝ)^(-(2+κ)/κ) := by
  let κ := min (ε/2) (1/4)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ' : κ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hκe : κ < ε := (min_le_left _ _).trans_lt (by linarith only [hε])
  let η := ε-κ
  have hη : 0 < η := sub_pos.mpr hκe
  obtain ⟨p,hp⟩ := exists_nat_gt (max 2 ((1+ε)/η))
  have hp₂ : (2:ℝ) < p := (le_max_left _ _).trans_lt hp
  have hp₀ : 0 < (p:ℝ) := (by norm_num : (0:ℝ) < 2).trans hp₂
  have hp' : 2 ≤ p := by exact_mod_cast hp₂.le
  let q := (p:ℝ).conjExponent
  have hpq : (p:ℝ).HolderConjugate q :=
    Real.HolderConjugate.conjExponent ((by norm_num : (1:ℝ) < 2).trans hp₂)
  have hp₁ : 0 < (p:ℝ)-1 := by linarith only [hp₂]
  have hq : 1 ≤ q := by
    change 1 ≤ (p:ℝ)/((p:ℝ)-1)
    exact (le_div_iff₀ hp₁).mpr (by simp)
  have hκq : 1+κ ≤ (1+ε)/q := by
    have hp₃ := (div_lt_iff₀ hη).mp ((le_max_right (2:ℝ) _).trans_lt hp)
    change 1+κ ≤ (1+ε)/((p:ℝ)/((p:ℝ)-1))
    rw [div_eq_mul_inv (1+ε),inv_div,← mul_div_assoc]
    apply (le_div_iff₀ hp₀).mpr
    dsimp only [η] at hp₃
    nlinarith only [hp₃]
  obtain ⟨P,hP⟩ := exists_nat_gt (max 2 (2*(2+κ)/κ))
  have hP₂ : (2:ℝ) < P := (le_max_left _ _).trans_lt hP
  have hP' : 2 ≤ P := by exact_mod_cast hP₂.le
  have hP₀ : 0 < (P:ℝ) := (by norm_num : (0:ℝ) < 2).trans hP₂
  have hP₃ := (div_lt_iff₀ hκ).mp ((le_max_right (2:ℝ) _).trans_lt hP)
  have hsave : 0 < κ-2*(2+κ)/(P:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hP₀).mpr (by nlinarith only [hP₃]))
  let b := (16:ℝ)^(-(2+κ)/κ)
  let δ := min (1/16) (b/8)
  have hδ : 0 < δ := lt_min (by norm_num) (by unfold b; positivity)
  refine ⟨κ,δ,q,p,P,hp',hP',hpq,hq,hκ,hκ',hκq,hsave,hδ,min_le_left _ _,?_⟩
  have hδb : δ ≤ b/8 := min_le_right _ _
  linarith only [hδb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

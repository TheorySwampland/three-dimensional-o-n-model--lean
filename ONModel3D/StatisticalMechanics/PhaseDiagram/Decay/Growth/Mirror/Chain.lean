module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Mirror.Tip

/-! One double label and two ordinary ones, large-charge/tensorhardy.md (8). The
exchange of labels joins the estimates of `Tip.lean` along a chain of axis points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The chain through two axis points, in terms of the roots of the axial values. -/
private theorem chain_arith {A B U V a u v Tuq Tpq Tup Tvq Tuv c Gp Gu Gv : ℝ} (hc : 1 ≤ c)
    (_ : 0 < B) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hua : u ≤ a) (hva : v ≤ a)
    (hA : A = a ^ 2) (hU : U = u ^ 2) (hV : V = v ^ 2) (hGp : Gp ≤ A) (hGu : Gu ≤ U)
    (hGv : Gv ≤ V) (hTup0 : 0 ≤ Tup)
    (hTup : Tup ≤ 2 * B * (u * a)) (hTvq0 : 0 ≤ Tvq) (hTvq : Tvq ≤ 2 * B * (v * a))
    (hTpq0 : 0 ≤ Tpq) (hTpq : Tpq ≤ 8 * c * (B * A)) (hTuq0 : 0 ≤ Tuq)
    (h₁ : A * Tuq ≤ 2 * (Gp * Tup) + 2 * (Gu * Tpq))
    (h₂ : A * Tuv ≤ 2 * (Gv * Tuq) + 2 * (Gu * Tvq)) :
    Tuv ≤ (12 + 32 * c) * B * (u * v) := by
  subst hA hU hV
  have hc0 : 0 < c := by linarith
  have hq : Tuq ≤ (4 + 16 * c) * B * (u * a) := by
    refine le_of_mul_le_mul_left (h₁.trans ?_) (pow_pos ha 2)
    have h₃ : Gp * Tup ≤ a ^ 2 * (2 * B * (u * a)) := mul_le_mul hGp hTup hTup0 (by positivity)
    have h₄ : Gu * Tpq ≤ u * a * (8 * c * (B * a ^ 2)) := by
      refine mul_le_mul (hGu.trans ?_) hTpq hTpq0 (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hua hu.le
    linarith
  refine le_of_mul_le_mul_left (h₂.trans ?_) (pow_pos ha 2)
  have h₃ : Gv * Tuq ≤ v * a * ((4 + 16 * c) * B * (u * a)) := by
    refine mul_le_mul (hGv.trans ?_) hq hTuq0 (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hva hv.le
  have h₄ : Gu * Tvq ≤ u * a * (2 * B * (v * a)) := by
    refine mul_le_mul (hGu.trans ?_) hTvq hTvq0 (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hua hu.le
  linarith

/-- One double label and two ordinary ones, tensorhardy.md (8). -/
theorem chain_bound (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, axial i j ν (r / 16) ≤ c * axial i j ν r →
      ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
        triple i j ν x u v ≤ C * double i j ν (r / 64) *
          √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))) := by
  refine ⟨12 + 32 * (|c| + 1), by positivity, fun r hr x u v hu hv => ?_⟩
  have P := profile h hij
  have hr' : axial i j ν (r / 16) ≤ (|c| + 1) * axial i j ν r := hr.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
      (P.pos r).le)
  rw [triple_translate h.stationary]
  generalize u - x = u at *
  generalize v - x = v at *
  obtain ⟨p, hp, hup⟩ := exists_leg h hij e hu
  obtain ⟨q, hq, hvq⟩ := exists_leg h hij e hv
  have hd := P.double_anti (Nat.div_le_self r 64)
  have hs {s : ℕ} (hs : r ≤ s) : √(axial i j ν s) ≤ √(axial i j ν r) := Real.sqrt_le_sqrt (P.anti hs)
  have h₁ := e.triangle P 0 u q p
  have h₂ := e.triangle P 0 u v q
  simp only [sub_zero, tip_charge h hp, tip_charge h hq] at h₁ h₂
  rw [triple_comm 0 q p] at h₁
  rw [Real.sqrt_mul (P.pos _).le]
  refine chain_arith (le_add_of_nonneg_left (abs_nonneg c)) (P.double_pos _)
    (Real.sqrt_pos.mpr (P.pos r)) (Real.sqrt_pos.mpr (P.pos _)) (Real.sqrt_pos.mpr (P.pos _))
    (hs hu) (hs hv) (Real.sq_sqrt (P.pos r).le).symm (Real.sq_sqrt (P.pos _).le).symm
    (Real.sq_sqrt (P.pos _).le).symm (le_refl (axial i j ν r)) (P.axis_le u) (P.axis_le v)
    (P.triple_nonneg 0 u p) (hup.trans ?_)
    (P.triple_nonneg 0 v q) (hvq.trans ?_) (P.triple_nonneg 0 p q)
    (tip_le h hij e (le_add_of_nonneg_left (abs_nonneg c)) hr' hp hq) (P.triple_nonneg 0 u q) h₁ h₂
  all_goals gcongr

/-- The field `Reflected.chain`. -/
theorem chain (h : BoundaryState β ν) (hij : i ≠ j) (e : Exchange i j ν) (c : ℝ) :
    ∃ C : ℝ, ∀ r : ℕ, 64 ≤ r → axial i j ν (r / 16) ≤ c * axial i j ν r →
      ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
        triple i j ν x u v ≤ C * double i j ν (r / 64) *
          √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))) := by
  obtain ⟨C, -, hC⟩ := chain_bound h hij e c
  exact ⟨C, fun r _ => hC r⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

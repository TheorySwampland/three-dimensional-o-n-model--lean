module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep a common logarithmic loss in the growth and vacuum
estimates. The low-energy test uses no additional power of that loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Thermal.Dose.Transport.Physical
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {D : VonNeumannAlgebra H} {V : Motion H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {q : Reading D Ω J l p} {F : H → ℝ} {d r s K P C : ℝ}

theorem Bounded.mono (h : Bounded q V F d r) (hr : r ≤ s) : Bounded q V F d s := by
  obtain ⟨w,hw,ha⟩ := h
  exact ⟨w,hw,fun z hz he => (ha z hz he).trans hr⟩

theorem amount_loss (u : ℝ) (m n : ℕ) (d : ℝ) (hk : 0 ≤ K) (P C : ℝ) :
    amount (P*Log.loss u n) (C*Log.loss u n) K d m ≤
      amount P C K d m * Log.loss u n := by
  have hh : 1 ≤ Log.loss u n := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have he := Projection.budget_nonneg (m+1)
  let b := Projection.budget (m+1)
  let x := Log.loss u n
  have hl : C*x+2+162*(P*x+8)*b ≤ (C+2+162*(P+8)*b)*x := by
    have hx : 1 ≤ x := hh
    have hb : 0 ≤ b := he
    linarith only [hx,mul_le_mul_of_nonneg_right hx hb]
  unfold amount
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hk)
    (by positivity : 0 ≤ (2:ℝ)^d)).trans_eq (by unfold x b; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end

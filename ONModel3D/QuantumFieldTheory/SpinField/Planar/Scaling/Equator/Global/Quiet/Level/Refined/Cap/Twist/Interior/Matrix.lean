module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control on the short real segment bounds the matrix element at one quarter of the modular period, uniformly in the standard real subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior

open Set
open scoped InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H} {x y v w : H} {B t k : ℝ} {a : ℂ}

open UniqueCFT.Modular (unitary Graph)
open UniqueCFT.Modular.Logarithm (power power_analytic power_real power_le)
open UniqueCFT.Modular.Borchers (strip)
variable [CompleteSpace H] {S : StandardSubspace H}

theorem along_le (hx : x ∈ S.toClosedSubmodule) :
    ‖Quarter.along S x (π/2)‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simpa only [sq] using Quarter.along_mid (Graph.fixed hx)

theorem center (hx : x ∈ S.toClosedSubmodule) (hk : 1 ≤ k)
    (hv : ∀ t : ℝ, |t| ≤ 1 → Real.exp (rate*k) * ‖⟪v,unitary S t x⟫_ℂ‖ ≤
      ⟪v,Quarter.along S x (π/2)⟫_ℝ) :
    ‖⟪v,Quarter.along S x (π/2)⟫_ℂ‖ ≤ ‖v‖ * ‖x‖ * Real.exp (-2*k) := by
  have h := Graph.fixed hx
  let L := innerSL ℂ v
  obtain ⟨hd,hc⟩ := power_analytic h
  have hf (z : ℂ) (hz : z ∈ strip) : ‖L (power S x z)‖ ≤ ‖v‖*‖x‖ := by
    have he := power_le h hz
    rw [max_self] at he
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  refine scalar (F := L ∘ power S x) hk (by positivity)
    (L.differentiable.comp_differentiableOn hd) (L.continuous.comp_continuousOn hc) hf ?_
  intro t ht
  rw [Function.comp_apply,power_real h,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    mul_comm]
  exact (hv t ht).trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (along_le hx) (norm_nonneg _)))

theorem close (hx : x ∈ S.toClosedSubmodule) (hk : 1 ≤ k) :
    ∃ p ∈ closure (budget (fun t => unitary S t x) (Real.exp (rate*k))),
      ‖Quarter.along S x (π/2)-p‖ ≤ ‖x‖ * Real.exp (-2*k) := by
  let y := Quarter.along S x (π/2)
  obtain ⟨p,hp,hl,hv⟩ := normal (Real.exp_pos (rate*k)).le (fun t => unitary S t x) y
  refine ⟨p,hp,?_⟩
  by_cases hz : y-p = 0
  · change ‖y-p‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← mul_assoc,← sq]
  exact hl.trans ((Complex.re_le_norm ⟪y-p,y⟫_ℂ).trans (center hx hk hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Signed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a positive arc estimate to arbitrary mixed directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}


theorem line (h : ContDiff ℝ ∞ f) (x u : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (x+t • u)) 0 =
      iteratedFDeriv ℝ n f x (fun _ => u) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g := fun y => f (x+y)
  have hg : ContDiff ℝ ∞ g := h.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (g ∘ L) 0 _ = _
  rw [L.iteratedFDeriv_comp_right hg _ (by simp),map_zero]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left,add_zero]
  simp [L]

theorem half_line (h : ContDiff ℝ ∞ f) (x u : E) (n : ℕ) :
    |iteratedFDeriv ℝ n f x (fun _ => u)| =
    2^n * |iteratedDeriv n (fun t : ℝ => f (x+(t/2) • u)) 0| := by
  rw [show (fun t : ℝ => f (x+(t/2) • u)) = fun t : ℝ => f (x+t • ((2:ℝ)⁻¹ • u))
    from funext fun t => by rw [smul_smul,div_eq_mul_inv],line h]
  have he := scalar (iteratedFDeriv ℝ n f x) (fun _ => (2:ℝ)⁻¹ • u) 2
  simpa only [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),abs_of_pos (two_pos : (0:ℝ) < 2)]
    using he

theorem price_signed (h : ContDiff ℝ ∞ f) (x : E) {C : ℝ}
    (v w : Fin n → E)
    (hb : ∀ s b : Finset (Fin n),
      |iteratedDeriv n (fun t : ℝ => f (x+(t/2) • ∑ j ∈ b, s.piecewise v w j)) 0| ≤ C) :
    |iteratedFDeriv ℝ n f x (v-w)| ≤ 2^n * (2^n * (2^n*C)) := by
  refine signed _ _ (symmetry h x) _ (fun s b => ?_)
  rw [half_line h]
  exact mul_le_mul_of_nonneg_left (hb s b) (by positivity)

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

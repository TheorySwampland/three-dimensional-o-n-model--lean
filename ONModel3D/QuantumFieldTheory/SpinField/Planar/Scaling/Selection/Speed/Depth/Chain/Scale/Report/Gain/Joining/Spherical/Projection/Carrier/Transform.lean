module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial and final chart adjustments preserve the two scale
estimates. The stride drops out because the inverse variation
is at most cubic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Tower
open QFTInfra.Foundation (Point)

variable {q : E →L[ℝ] U} {s : U →L[ℝ] E} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r c H : ℝ} {z : Point 2}
    {A B : E →L[ℝ] G}

def charge (s : U →L[ℝ] E) (K H C : ℝ) :=
  max ((1+H)*K*(1+H)) ((1+H)*(2*K+K*H*‖s‖*C))

theorem Aligned.transform (w : Aligned q s T D z r c K)
    (hk : 0 ≤ K) (hr : 0 ≤ r) (ha : ‖A‖ ≤ H) (hb : ‖B‖ ≤ H)
    (hd : Blind D) (hc : ∀ x, ‖z‖ ≤ c → r*‖x‖ ≤ C*‖q (T (s x))‖) :
    Aligned q s T (change A B D) z r c (charge s K H C) := by
  have hH := (norm_nonneg _).trans ha
  have hp : 0 ≤ 1+H := by positivity
  have h₀ : ‖adjust (-B)‖ ≤ 1+H :=
    (adjust_norm _).trans (add_le_add le_rfl ((norm_neg B).le.trans hb))
  refine ⟨?_,w.adjust_read hd,?_⟩
  · intro x hx
    have h := w.high (adjust A x) hx
    have he := (adjust A).le_of_opNorm_le ((adjust_norm _).trans (add_le_add le_rfl ha)) x
    refine ((adjust (-B)).le_of_opNorm_le h₀ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left he (by positivity))) hp).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hr) (norm_nonneg _))
    exact le_of_eq (by ring)
  intro hz x
  refine ((adjust (-B)).le_of_opNorm_le h₀ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (w.adjust_cost hk hr ha hz x (hc x hz)) hp).trans ?_
  rw [← mul_assoc]
  have hn : 0 ≤ charge s K H C := le_trans (mul_nonneg (mul_nonneg hp hk) hp) (le_max_left ..)
  exact mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_mul_of_one_le_left hn one_le_two)) (norm_nonneg _)

variable {b : ℕ} {γ : ℝ}

theorem lower_kernel (f : Tower.Kernel E U b γ c C)
    (hr : r*(b:ℝ)^3 ≤ 1) (hp : 0 ≤ r)
    (x : U) (hz : ‖z‖ ≤ c) :
    r*‖x‖ ≤ 2*C*‖f.q (f.T z (f.s x))‖ := by
  have hh := f.back (f.L x)
  rw [f.L.symm_apply_apply] at hh
  have ht := lower f hz x
  have hC := zero_le_one.trans f.one
  have hu := mul_le_mul_of_nonneg_left hr (mul_nonneg hC (norm_nonneg (f.L x)))
  linarith only [mul_le_mul_of_nonneg_left hh hp,hu,mul_le_mul_of_nonneg_left ht hC]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real

/-! The real boundary controls the Euclidean point of a chain on a positive ray. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter Set
open Probe (Clock chain realConjugate)
open UniqueCFT.Diamond.Domain (UpperBound)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {k : ℕ} (h : Clock C Ω)

include h

private theorem ray_chain_upper (B : Fin k → H →L[ℂ] H) (d : Fin k → ℝ)
    (hd : ∀ i, 0 < d i) :
    UpperBound (fun z => chain C Ω k (fun i => z * (d i : ℂ)) B) ((∑ i, ‖B i‖) ^ k) := by
  let L (z : ℂ) (i : Fin k) := z * (d i : ℂ)
  have hL : Differentiable ℂ L := differentiable_pi.mpr fun i => differentiable_id.mul_const _
  have him (z : ℂ) (i : Fin k) : (L z i).im = z.im * d i := by
    simp [L, Complex.mul_im]
  have h₁ : MapsTo L {z : ℂ | 0 ≤ z.im} {a | ∀ i, 0 ≤ (a i).im} := by
    intro z hz i
    rw [him]
    exact mul_nonneg hz (hd i).le
  have h₂ : MapsTo L {z : ℂ | 0 < z.im} {a | ∀ i, 0 < (a i).im} := by
    intro z hz i
    rw [him]
    exact mul_pos hz (hd i)
  have hb (i : Fin k) : ‖B i‖ ≤ ∑ j, ‖B j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (B j)) (Finset.mem_univ i)
  exact ⟨(h.chain_differentiable k B).comp hL.differentiableOn h₂,
    (h.chain_continuous k B).comp hL.continuous.continuousOn h₁,
    fun z hz => h.chain_bound (Finset.sum_nonneg fun i _ => norm_nonneg (B i)) (L z) B (h₁ hz) hb⟩

theorem ray_chain_real (B : Fin k → H →L[ℂ] H) (d : Fin k → ℝ) (s : ℝ) :
    chain C Ω k (fun i => (s : ℂ) * (d i : ℂ)) B =
      (List.ofFn (fun i => realConjugate C (chainTime s d i) (B i))).prod Ω := by
  have he := Transfer.chain_real_translate h B (chainTime s d) 0
  simpa only [sub_zero, Complex.ofReal_zero, neg_zero, h.zero, one_apply_eq_self,
    chainTime_increments, Complex.ofReal_mul, realConjugate] using he

theorem ray_chain_inner_zero (B : ℕ → Fin k → H →L[ℂ] H) (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    {R : ℝ} (hb : ∀ n (u : Fin k → ℝ), ‖(List.ofFn fun i => realConjugate C (u i) (B n i)).prod Ω‖ ≤ R)
    (u : H) (hreal : ∀ s : ℝ,
      Tendsto (fun n => ⟪u, chain C Ω k (fun i => (s : ℂ) * (d i : ℂ)) (B n)⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪u, chain C Ω k (fun i => Complex.I * (d i : ℂ)) (B n)⟫_ℂ) atTop (𝓝 0) := by
  let F (n : ℕ) (z : ℂ) := chain C Ω k (fun i => z * (d i : ℂ)) (B n)
  have hF (n : ℕ) : UpperBound (fun z => ⟪u, F n z⟫_ℂ) (‖u‖ * (∑ i, ‖B n i‖) ^ k) := by
    have hn := ray_chain_upper h (B n) d hd
    exact ⟨(innerSL ℂ u).differentiable.comp_differentiableOn hn.hol,
      (innerSL ℂ u).continuous.comp_continuousOn hn.cont, fun z hz =>
        (norm_inner_le_norm u (F n z)).trans
          (mul_le_mul_of_nonneg_left (hn.bound z hz) (norm_nonneg u))⟩
  refine ray_zero (B := ‖u‖ * R) hF ?_ hreal
  intro n s
  refine (norm_inner_le_norm u (F n s)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))
  change ‖chain C Ω k (fun i => (s : ℂ) * (d i : ℂ)) (B n)‖ ≤ R
  rw [ray_chain_real h (B n) d s]
  exact hb n (chainTime s d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

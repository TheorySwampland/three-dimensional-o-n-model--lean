module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Weight
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The long-step memory has an exponential moment in signed physical time. Its rate is chosen after fixing the step length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

open Exterior (weight weight_pos)

variable (h : Channel t f g D e q) (N : K →L[ℝ] W) (k : ℕ)

local notation "R" => rest t f g D
local notation "B" => source t f g D e
local notation "I" => ContinuousLinearMap.inl ℝ K W

include h

theorem kernel_bound (j : ℕ) :
    ‖kernel t f g D e N (j+1)‖ ≤
      (‖I‖ * ‖g‖ * ‖(1 : H →L[ℝ] H)‖ * ‖B‖) * q^j := by
  rw [kernel,norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hm : ‖(R^j).comp B‖ ≤ q^j * ‖(1 : H →L[ℝ] H)‖ * ‖B‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h.power_bound j) (norm_nonneg _))
  have hn := (ContinuousLinearMap.opNorm_comp_le g ((R^j).comp B)).trans
    (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)

theorem moment {ρ : ℝ} (hr : 0 < ρ) (hl : q < ρ^k) :
    Summable fun j => ‖kernel t f g D e N j‖ * (weight ρ (offset k j))⁻¹ := by
  let a := ‖I‖ * ‖g‖ * ‖(1 : H →L[ℝ] H)‖ * ‖B‖
  have hs := summable_geometric_of_lt_one (div_nonneg h.nonneg (pow_nonneg hr.le k))
    ((div_lt_one (pow_pos hr k)).mpr hl)
  apply (summable_nat_add_iff 1).mp
  refine .of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _)
    (inv_nonneg.mpr (weight_pos hr _).le)) (fun j => ?_) (hs.mul_left (a*(ρ^k)⁻¹))
  refine (mul_le_mul_of_nonneg_right (kernel_bound h N j)
    (inv_nonneg.mpr (weight_pos hr _).le)).trans_eq ?_
  rw [weight,offset,Int.natAbs_neg,Int.natAbs_natCast,pow_mul,pow_succ,mul_inv,
    div_eq_mul_inv,mul_pow,inv_pow]
  unfold a
  ring

theorem choose_rate :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1,
      Summable fun j => ‖kernel t f g D e N j‖ * (weight ρ (offset k j))⁻¹ := by
  have hh : Tendsto (fun ρ : ℝ => ρ^k) (𝓝[<] 1) (𝓝 (1^k)) :=
    (continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow] at hh
  obtain ⟨ρ,⟨hr,_,_⟩,hl,hs⟩ := ((Exterior.weight_interval k h.small).and
    ((hh.eventually (lt_mem_nhds h.small)).and self_mem_nhdsWithin)).exists
  exact ⟨ρ,⟨hr,hs⟩,moment h N k hr hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end

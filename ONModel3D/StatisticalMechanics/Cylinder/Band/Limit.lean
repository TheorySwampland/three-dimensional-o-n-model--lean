module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Heat
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The ordinary cube pressure error controls the diagonal heat cost.
A polynomial upper bound on the axial heat trace suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Filter Real
open Shape (widths)
open scoped Topology

variable {N : ℕ+} {β ρ P c ε : ℝ}

theorem width_limit : Tendsto (fun L : ℕ+ => (L.val:ℝ)) widths atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).mono_left Shape.widths_le

theorem theta_cost
    (ht : ∃ K : ℝ, ∀ᶠ L in widths, Shape.theta N L β 1 ≤ K * (L.val : ℝ)^Shape.d N)
    (hε : 0 < ε) :
    ∀ᶠ L in widths, Shape.theta N L β 1 ≤ exp (ε * L.val) := by
  obtain ⟨K,hK⟩ := ht
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (Shape.d N) ε hε).comp
      width_limit).const_mul K
  rw [mul_zero] at h
  filter_upwards [hK,h.eventually (gt_mem_nhds zero_lt_one)] with L hL hl
  simp only [Function.comp_apply,neg_mul,exp_neg,← mul_div_assoc,← div_eq_mul_inv] at hl
  exact hL.trans ((div_lt_one (exp_pos _)).mp hl).le

theorem of_limits (hβ : 0 ≤ β)
    (ht : ∃ K : ℝ, ∀ᶠ L in widths, Shape.theta N L β 1 ≤ K * (L.val : ℝ)^Shape.d N)
    (hp : Tendsto (fun L : ℕ+ => (Real.log (Spectral.partition N L β L.val) -
      (L.val:ℝ)^3 * P) / L.val) widths (𝓝 0)) : Increment.Bands N β := by
  apply bands hβ
  exact high_of_heat hβ (fun _ he => theta_cost ht he) (fun _ he =>
    Skew.bound_of_limit hβ hp (by norm_num : (0:ℝ) < 1/256) he)

theorem cube_error (hρ : 0 < ρ) (h : Shape.Pressure N β ρ P c) :
    Tendsto (fun L : ℕ+ => (Real.log (Spectral.partition N L β L.val) -
      (L.val:ℝ)^3 * P) / L.val) widths (𝓝 0) := by
  let K := Shape.d N * (log ρ + c + Shape.B 1) - log (Shape.cN N)
  have hu := (h 1 one_pos).div_atTop width_limit
  have hv := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp width_limit).const_mul (Shape.d N)
  have he := (hu.add hv).add (width_limit.const_div_atTop K)
  rw [mul_zero,add_zero,add_zero] at he
  refine he.congr fun L => ?_
  simp only [K,Function.comp_apply,id_eq,Shape.D,Shape.Z,Nat.cast_one,one_mul,div_one,
    log_mul hρ.ne' (Shape.width_pos L).ne']
  ring

theorem of_pressure (hβ : 0 ≤ β) (hρ : 0 < ρ) (h : Shape.Pressure N β ρ P c) :
    Increment.Bands N β := by
  obtain ⟨K,_,hK⟩ := h.theta_le hβ hρ
  exact of_limits hβ ⟨K,hK 1 one_pos⟩ (cube_error hρ h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end

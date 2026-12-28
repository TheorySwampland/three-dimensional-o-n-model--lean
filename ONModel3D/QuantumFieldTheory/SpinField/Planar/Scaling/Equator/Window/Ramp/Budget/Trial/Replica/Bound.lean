module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Limit

/-! A uniform integrable majorant for all copies at fixed lattice
data. The bound may depend on the moment order and the white tags. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

private theorem scalar (n : ℕ) (a : ℝ) :
    |(1 + (n : ℝ)⁻¹ * a)^n| ≤ Real.exp |a| := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have h : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_pow]
  have hu : |1 + (n : ℝ)⁻¹ * a| ≤ Real.exp ((n : ℝ)⁻¹ * |a|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos (inv_pos.mpr h),add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (abs_nonneg _) hu n).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_inv_cancel_left₀ h.ne']

theorem continuous_packet (n : ℕ) :
    Continuous (fun v : Fin k → Channel.Vector => packet v n) := by
  obtain ⟨F,hF,h⟩ := average_expansion (k := k)
  simp only [packet,h]
  exact (continuous_const.add (continuous_const.mul (continuous_second.add
    (continuous_const.mul (hF.comp (continuous_id.prodMk continuous_const)))))).pow n

theorem packet_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {v : Ω → Fin k → Channel.Vector} (hv : Continuous v) :
    ∃ C : ℝ, ∀ w n, |packet (v w) n| ≤ C := by
  obtain ⟨F,hF,h⟩ := average_expansion (k := k)
  let g (p : Ω × ℝ) := second (v p.1) + p.2 * F (v p.1,p.2)
  have hg : Continuous g :=
    (continuous_second.comp (hv.comp continuous_fst)).add (continuous_snd.mul
      (hF.comp ((hv.comp continuous_fst).prodMk continuous_snd)))
  have hk : IsCompact ((Set.univ : Set Ω) ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨Real.exp B, fun w n => ?_⟩
  rw [packet,h,amplitude_sq]
  refine (scalar n _).trans (Real.exp_le_exp.mpr ?_)
  rw [← Real.norm_eq_abs]
  exact hB (w,amplitude n) ⟨Set.mem_univ _,amplitude_mem n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end

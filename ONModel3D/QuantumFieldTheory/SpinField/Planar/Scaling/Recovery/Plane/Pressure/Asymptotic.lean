module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Grid.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Torus
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Telescope

/-! The absolute pressure jump is uniformly bounded at all sufficiently
large even widths. The cylinder telescope gives the bulk-pressure input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open Filter StatisticalMechanics StatisticalMechanics.Cylinder PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

/-- The doubling jump has a constant absolute bound for every even
side of length at least 32. -/
theorem jump_abs_bound {K : ℝ} (hK : 0 ≤ K) (hc : Comparisons K)
    (L : ℕ+) (hL : Even L.val) (h32 : 32 ≤ L.val) :
    |Excess.jump 2 L betaChi| ≤ 8*(64:ℝ)^3*K := by
  have h4 : 4 ≤ L.val := by omega
  have hdouble : Even (2*L : ℕ+).val := by
    change Even (2*L.val)
    exact even_two_mul _
  have h4' : 4 ≤ (2*L : ℕ+).val := by
    change 4 ≤ 2*L.val
    omega
  let S : Threshold.Side := ⟨L.val,hL,h4⟩
  have hb := Grid.jump_bound hK hc S h32
  have hv : value (Threshold.project S) Finset.univ =
      Real.log (Spectral.partition 2 L betaChi L.val) :=
    congrArg Real.log (partition_spectral L hL h4)
  have hv' : value (Threshold.project (Grid.twice S)) Finset.univ =
      Real.log (Spectral.partition 2 (2*L) betaChi (2*L).val) :=
    congrArg Real.log (partition_spectral (2*L) hdouble h4')
  rw [hv,hv'] at hb
  have hmono := Excess.pressure_le 2 betaChi_pos.le hL hdouble
    (show 2*L.val ≤ (2*L : ℕ+).val from le_rfl)
  unfold Excess.pressure at hmono
  have hcross := (div_le_div_iff₀
    (pow_pos (Shape.width_pos (2*L)) 3) (pow_pos (Shape.width_pos L) 3)).mp hmono
  rw [Excess.twice_val] at hcross
  have hj : Excess.jump 2 L betaChi ≤ 0 := by
    unfold Excess.jump
    apply sub_nonpos.mpr
    apply (mul_le_mul_iff_right₀ (pow_pos (Shape.width_pos L) 3)).mp
    convert hcross using 1 <;> ring
  rw [abs_of_nonpos hj]
  unfold Excess.jump
  linarith only [hb]

theorem asymptotic (h : ∃ K : ℝ, 0 ≤ K ∧ Comparisons K) :
    StatisticalMechanics.Cylinder.Skew.Input 2 betaChi
      (StatisticalMechanics.Cylinder.Excess.bulk 2 betaChi) := by
  obtain ⟨K,hK,hc⟩ := h
  apply Excess.input_of_jump betaChi_pos.le
  have ha : ∀ᶠ L : ℕ+ in Shape.widths, |Excess.jump 2 L betaChi| ≤ 8*(64:ℝ)^3*K := by
    filter_upwards [Shape.even,Skew.width_limit.eventually_ge_atTop 32] with L hL h32
    exact jump_abs_bound hK hc L hL (by exact_mod_cast h32)
  have hd : Tendsto (fun L : ℕ+ => (8*(64:ℝ)^3*K)/(L.val:ℝ)) Shape.widths (𝓝 0) :=
    tendsto_const_nhds.div_atTop Skew.width_limit
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hd)
  filter_upwards [ha] with L hL
  rw [Function.comp_apply,abs_div,abs_of_pos (Shape.width_pos L)]
  exact div_le_div_of_nonneg_right hL (Shape.width_pos L).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end

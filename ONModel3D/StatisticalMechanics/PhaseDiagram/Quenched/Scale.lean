module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Pressure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockGreen

/-! Dyadic scales for continuity/quenched.md, lines 60, 72–76 and 80–88.
With M = 2^(n+1), the rate is M⁻³⁰. The block error, expected sample
size, boundary ratio and outer scale reduce to M⁻⁶, M³, M⁻¹ and M². -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter StatMech.FrontierA
open scoped Topology

theorem innerIndex_le_middle (n : ℕ) : innerIndex n ≤ middle n := by
  unfold innerIndex middle
  omega

theorem middle_le_outer (n : ℕ) : middle n ≤ outer n := by
  unfold middle outer
  omega

theorem innerIndex_le_outer (n : ℕ) : innerIndex n ≤ outer n :=
  (innerIndex_le_middle n).trans (middle_le_outer n)

theorem tendsto_innerIndex : Tendsto innerIndex atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id
  change n ≤ 11*n+9
  omega

theorem tendsto_middle : Tendsto middle atTop atTop :=
  tendsto_atTop_mono innerIndex_le_middle tendsto_innerIndex

theorem tendsto_outer : Tendsto outer atTop atTop :=
  tendsto_atTop_mono middle_le_outer tendsto_middle

theorem side_innerIndex (n : ℕ) : isingDyadicSide (innerIndex n) = (2^(n+1))^11 := by
  rw [isingDyadicSide_eq,← pow_mul,innerIndex]
  congr 1
  omega

theorem side_middle (n : ℕ) : isingDyadicSide (middle n) = (2^(n+1))^12 := by
  rw [isingDyadicSide_eq,← pow_mul,middle]
  congr 1
  omega

theorem side_outer (n : ℕ) : isingDyadicSide (outer n) = (2^(n+1))^32 := by
  rw [isingDyadicSide_eq,← pow_mul,outer]
  congr 1
  omega

theorem rate_eq_inv_pow (n : ℕ) : rate n = (((2 : ℝ)^(n+1))^30)⁻¹ := by
  rw [rate,one_div,inv_pow,inv_pow]

private theorem tendsto_scale : Tendsto (fun n : ℕ => (2 : ℝ)^(n+1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)

theorem rate_mul_middle_sq (n : ℕ) :
    rate n * (isingDyadicSide (middle n) : ℝ)^2 = (((2 : ℝ)^(n+1))^6)⁻¹ := by
  rw [rate_eq_inv_pow,side_middle]
  push_cast
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_mul,eq_comm,
    mul_inv_eq_iff_eq_mul₀ (by positivity),← pow_add]

theorem rate_mul_inner_card (n : ℕ) :
    rate n * ((Periodic.cube (innerIndex n)).card : ℝ) = ((2 : ℝ)^(n+1))^3 := by
  rw [rate_eq_inv_pow,Periodic.cube_card,side_innerIndex]
  push_cast
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_mul,← pow_add]

theorem inner_div_middle (n : ℕ) :
    (isingDyadicSide (innerIndex n) : ℝ) / isingDyadicSide (middle n) = ((2 : ℝ)^(n+1))⁻¹ := by
  rw [side_innerIndex,side_middle]
  push_cast
  rw [div_eq_iff (by positivity),eq_comm,inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_succ']

theorem rate_mul_outer (n : ℕ) :
    rate n * (isingDyadicSide (outer n) : ℝ) = ((2 : ℝ)^(n+1))^2 := by
  rw [rate_eq_inv_pow,side_outer]
  push_cast
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_add]

theorem tendsto_rate_mul_middle_sq :
    Tendsto (fun n => rate n * (isingDyadicSide (middle n) : ℝ)^2) atTop (𝓝 0) := by
  simp_rw [rate_mul_middle_sq]
  exact (tendsto_scale.atTop_pow₀ (by decide : 6 ≠ 0)).inv_tendsto_atTop

theorem tendsto_rate_mul_inner_card :
    Tendsto (fun n => rate n * ((Periodic.cube (innerIndex n)).card : ℝ)) atTop atTop := by
  simp_rw [rate_mul_inner_card]
  exact tendsto_scale.atTop_pow₀ (by decide)

theorem tendsto_inner_div_middle :
    Tendsto (fun n => (isingDyadicSide (innerIndex n) : ℝ) / isingDyadicSide (middle n))
      atTop (𝓝 0) := by
  simp_rw [inner_div_middle]
  exact tendsto_scale.inv_tendsto_atTop

theorem tendsto_rate_mul_outer :
    Tendsto (fun n => rate n * (isingDyadicSide (outer n) : ℝ)) atTop atTop := by
  simp_rw [rate_mul_outer]
  exact tendsto_scale.atTop_pow₀ (by decide)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

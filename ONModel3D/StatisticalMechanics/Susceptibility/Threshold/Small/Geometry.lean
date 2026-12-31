module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Decay
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Region
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The microscopic separation, the arm depth and the prediction radius
are three fixed fractions of the mesh size. Rounding is performed only
after choosing the fractions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open PhaseDiagram Filter Determinant Direction QuantumFieldTheory.SpinField
open Decay.Tensor (point corner point_sub norm_corner_le)
open Decay.Chain (site_norm)
open NonGaussian (IsBoundaryPhase)
open NonGaussian.Threshold (beta_pos)
open Planar.Scaling.Thermal.Dose (arm)
open Critical (mem_box_norm)
open scoped Topology

variable {x z : Point} {t β δ : ℝ} {J k : ℕ}

private theorem rounded (h : dist x z < t) :
    ∀ᶠ R : ℕ in atTop, ‖corner R z - corner R x‖ ≤ t * R := by
  have he := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually
    (gt_mem_nhds (show 0 < (t - dist x z) / 2 by linarith))
  filter_upwards [eventually_ge_atTop 1, he] with R hR hr
  apply site_norm hR
  rw [point_sub, ← dist_eq_norm]
  have hx := norm_corner_le hR x
  have hz := norm_corner_le hR z
  rw [← dist_eq_norm, dist_comm] at hx
  rw [← dist_eq_norm] at hz
  have hc := dist_triangle (point R (corner R z)) z (point R (corner R x))
  have hd := dist_triangle z x (point R (corner R x))
  rw [dist_comm z x] at hd
  linarith only [hr,hx,hz,hc,hd]

theorem rounded_box (x z : Point) :
    ∃ T : ℕ, ∀ᶠ R in atTop, corner R z - corner R x ∈ box (T*R) := by
  obtain ⟨T,hT⟩ := exists_nat_gt (dist x z)
  refine ⟨T,(rounded hT).mono fun R hR => ?_⟩
  rwa [mem_box_norm, Nat.cast_mul]

private theorem rounded_small (hk : 1 ≤ k) (h : dist x z < 1 / (2 * (k:ℝ))) :
    ∀ᶠ R : ℕ in atTop, corner R z - corner R x ∈ box (R/k) := by
  filter_upwards [rounded h, (Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk)).eventually_ge_atTop 1]
    with R hR hr
  rw [mem_box_norm]
  apply hR.trans
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have he : (R:ℝ) ≤ k * ((R/k : ℕ) + 1 : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ R hk).le
  have hr' : 1 ≤ ((R/k : ℕ):ℝ) := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith only [he, mul_le_mul_of_nonneg_left hr' hk'.le]

theorem Arm.window [IsBoundaryPhase β] (ha : Arm β) (hd : Density β)
    (hδ : 0 < δ) (hJ : 1 ≤ J) (z : Point) :
    ∀ᶠ x in 𝓝 z, ∀ᶠ R : ℕ in atTop,
      let D := Grid.interior R J z
      corner R x ∈ D ∧ corner R z ∈ D ∧
        arm β D (corner R x) * arm β D (corner R z) ≤
          δ * spinTwoPoint (XY.freeState β) (corner R z - corner R x) := by
  obtain ⟨k,hk,h⟩ := ha.small hd hδ
  have hl : 1 ≤ J*4*k := by change 0 < J*4*k; positivity
  have hs := Nat.tendsto_div_const_atTop (show J*4 ≠ 0 by positivity)
  have hr := Nat.tendsto_div_const_atTop (Nat.ne_of_gt hl)
  filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * ((J*4*k:ℕ):ℝ)))]
    with x hx
  filter_upwards [hs.eventually h, hs.eventually_ge_atTop 1, hr.eventually_ge_atTop 1,
    rounded_small hl (Metric.mem_ball.mp hx)] with R hR hS hT hw
  let s := R / (J*4)
  let r := R / (J*4*k)
  have hkrs : k*r ≤ s := by
    change k * (R / (J*4*k)) ≤ _
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have hrs := (Nat.le_mul_of_pos_left r hk).trans hkrs
  have hd' : s+s ≤ R / J - 1 := by
    change 1 ≤ R / (J*4) at hS
    dsimp only [s]
    rw [← Nat.div_div_eq_div_mul] at hS ⊢
    omega
  obtain ⟨hu,hv,he⟩ := double_arm (beta_pos (β := β)).le (Critical.Cut.box_subset hrs hw) hd'
  exact ⟨hu,hv,he.trans (hR r hT hkrs _ hw)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

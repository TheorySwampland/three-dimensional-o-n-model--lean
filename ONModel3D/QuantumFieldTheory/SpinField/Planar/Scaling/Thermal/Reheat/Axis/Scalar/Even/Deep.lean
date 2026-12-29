module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Mirror

/-! Centered reflected pairs of fixed separation have small
vacuum norm at large time, uniformly in both spatial positions.
No homogeneity is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Filter QFTInfra.Foundation
open scoped Topology


variable {S : LatticeFamily} {Q : FieldLaw 2} {η r : ℝ}

theorem profile_vanishes (h : Strict (profile Q) η) : Tendsto (profile Q) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,hb⟩ := h.growth
  have ht : Tendsto (fun y : ℝ => c * y^(1+η)) atTop atTop :=
    (tendsto_rpow_atTop (add_pos one_pos h.gap)).const_mul_atTop hc
  have hl : Tendsto (fun y : ℝ => profile Q 1 / (c * y^(1+η))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using ht.inv_tendsto_atTop.const_mul (profile Q 1)
  refine squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    exact (h.positive y hy).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hp := one_pos.trans_le hy
  refine (le_div_iff₀' (by positivity : 0 < c * y^(1+η))).mpr ?_
  simpa only [div_one] using (hb 1 y one_pos hy).1

def variance (Q : FieldLaw 2) (Y : Config 2 2) :=
  covariance (Equator.Magnetic.kernel Q) (fun _ => 0) (fun _ => 0) Y (twin Y)

theorem deep (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Strict (profile Q) η) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ Y : Config 2 2, Rotation.Positive 0 Y →
      (∀ k, R/16 < Y k 0) → radius (Y 1-Y 0) = r → Real.sqrt |variance Q Y| < ε := by
  let C := profile Q r + 1
  have hC : 0 < C := add_pos (h.positive r hr) one_pos
  obtain ⟨B,_,hb⟩ := connected_bound hS hQ (fun _ : Fin 2 => 0) (fun _ : Fin 2 => 0)
    (by decide) hC.le
  have hc : Continuous fun u : ℝ => B * u^2 := by fun_prop
  obtain ⟨u,hu,hu',hsmall⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ B*u^2 < ε^2 := by
    have hs := (hc.tendsto 0).eventually_lt_const
      (show B * (0:ℝ)^2 < ε^2 by simpa using sq_pos_of_pos hε)
    have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
    exact (hu.and
      (hs.filter_mono nhdsWithin_le_nhds)).exists.imp fun _ he => ⟨he.1.1,he.1.2,he.2⟩
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((profile_vanishes h).eventually_lt_const (mul_pos hC hu))
  filter_upwards [eventually_ge_atTop (8*d)] with R hR Y hY hy hs
  have hwithin : profile Q r < C := lt_add_one _
  refine (Real.sqrt_lt' hε).mpr ((hb Y (twin Y) (twin_injective hY) ?_ ?_ u hu hu' ?_).trans_lt hsmall)
  · intro i j hij
    rwa [(twin_within hs i j hij).1]
  · intro i j hij
    rwa [(twin_within hs i j hij).2]
  intro i j
  exact hd _ (by linarith only [hR,twin_cross hy i j])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end

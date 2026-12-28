module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Bottom

/-! The sign is forced by the genuine Gibbs readings, after the
terminal heat step. The radial vector itself may have either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution SimpleBottom PositivePlane Portion plane_inner_nonneg)
open Selection.Threshold (Fiber)
open Wall (vacuum)
open Delete.Exterior (aligned_product)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
  {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}
  {K : Family N Axial.width}

theorem terminal_nonneg [l.NeBot] (hn : Tendsto N l atTop)
    (h : Aligned C x D K) (z : ι → Space)
    (hz : ∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(z i))
    (ht : Tendsto (fun i => dist (z i) ((C 1).test χ i)) l (𝓝 0)) :
    ∀ᶠ j in atTop, 0 ≤ ⟪D (x.state j),P.ground χ⟫_ℝ := by
  have hu : Tendsto (fun i => (N i : ℝ) / N i) l (𝓝 ((2:ℝ)^(0:ℤ))) := by
    rw [zpow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact (div_self (by positivity : (N i:ℝ) ≠ 0)).symm
  filter_upwards [h,eventually_ge_atTop 3] with j hj hj'
  have ha := hj 0 (by omega) N hu
  simp only [zpow_zero,zero_add,Int.toNat_natCast] at ha
  have hm := aligned_product ha (show Tendsto (fun i =>
    dist (z i) ((C 1).lift i (P.ground χ))) l (𝓝 0) from ht)
  refine ge_of_tendsto hm ?_
  filter_upwards [hz,(size_large (Axial.width_pos j) hn).eventually_ge_atTop 1] with i hi hs
  have hp : Portion (sample K j i) (radius (Axial.width j) (N i)) (sample K j i) :=
    ⟨read_depends hs _,sample_nonneg _ _ _,fun _ => le_rfl⟩
  exact plane_inner_nonneg (hp.plane_nonneg _) hi

theorem coefficient [l.NeBot] (hn : Tendsto N l atTop)
    (hs : SimpleBottom P χ) (hx : P.project χ (x.state 0) = x.state 0)
    (ht : terminal χ D = P.ground χ) (h : Aligned C x D K)
    (z : ι → Space) (hz : ∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(z i))
    (hu : Tendsto (fun i => dist (z i) ((C 1).test χ i)) l (𝓝 0)) :
    0 ≤ ⟪x.state 0,P.ground χ⟫_ℝ := by
  have ha := (D.continuous.tendsto _).comp (ground_limit (x.component hx))
  have hc := (ha.const_smul ((2:ℝ)^(P.bottom χ))).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := P.ground χ))
  have hb : (x.component hx).mode (P.bottom χ) =
      ⟪x.state 0,P.ground χ⟫_ℝ • P.ground χ := bottom hs hx
  rw [hb,map_smul,smul_comm,show (2:ℝ)^(P.bottom χ) • D (P.ground χ) = _ from ht,
    real_inner_smul_left,real_inner_self_eq_norm_sq,P.unit,one_pow,mul_one] at hc
  refine ge_of_tendsto hc ?_
  filter_upwards [terminal_nonneg hn h z hz hu] with j hj
  change 0 ≤ ⟪(2:ℝ)^(P.bottom χ) • D ((((2:ℝ)^j)^(P.bottom χ)) • x.state j),P.ground χ⟫_ℝ
  rw [map_smul,real_inner_smul_left,real_inner_smul_left]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hj)

theorem choose [l.NeBot] (hn : Tendsto N l atTop)
    (hs : SimpleBottom P χ) (hx : P.project χ (x.state 0) = x.state 0)
    (ht : terminal χ D = P.ground χ) (h : Aligned C x D K)
    (hp : PositivePlane (C 1)) (hg : ⟪x.state 0,P.ground χ⟫_ℝ ≠ 0) :
    ∃ c > (0:ℝ), x.mode (P.bottom χ) = c • P.ground χ := by
  obtain ⟨z,hz,hu⟩ := hp _ (P.pos χ)
  exact ⟨_,lt_of_le_of_ne (coefficient hn hs hx ht h z hz hu) hg.symm,bottom hs hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

/-! Regularity of single visits throughout a finite corridor
implies the relative shell estimate. The cost of restoring the new
Gaussian panel is chosen before the ratio and all prior records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics Scale Grid
open NonGaussian (boxSum)
open Trial.Relay (FreeExterior)

variable {ν : State} {α C E C' γ κ U : ℝ} {J : ℕ}

theorem shell_of_regular (h : Growth ν α C) (a : Reserve α J)
    (b : Bridge.Calibration ν E C' γ)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*κ ≤ tolerance α)
    (hU : 0 ≤ U) (hr : Plan.Regular ν α C J (2*U)) :
    a.shell ν C U κ := by
  have hε : 0 < tolerance α/4 := by
    unfold tolerance separation margin
    have := h.pos
    positivity
  obtain ⟨F,hF,hprice⟩ := Bridge.Relative.finite b hε 6
  let B := max 1 (500*(2*U)*F*C)
  apply a.shell_of_withheld h hh hs hκ hU (show 1 ≤ B from le_max_left _ _) hF
    (le_max_right _ _) hprice
  filter_upwards [hr] with N he
  intro R i c J₀ P S Λ V t G σ X Z Y₀ Y μ W hm hw _ hμ hΛ hV hp hy' hy₀ hy hx _ hz hu
    hcost hB p _ q
  have hv : W ⊆ V := subset_union_right.trans (subset_union_left.trans hV)
  have hd : precision t.α ν R t.r / boxSum ν R ≤ whitePrice ν t.α R t.r := by
    simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
  have hu' : 2*Z/X ≤ 2*U * whitePrice ν t.α R t.r := by
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hd hU)) zero_le_two
  obtain ⟨hproj,hstab⟩ := he t G hm.growth hm.constant hm.steps p hw hμ
    (FreeExterior.finite hΛ σ) hV hp hx hz hu' hy₀ hy q
  apply q.finite hμ hw hV hp hy.1 (Plan.limited hz hy₀ hy hv).2 hproj hstab hB
  rwa [Visit.mask_disjoint hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

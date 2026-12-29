module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Scales
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! Choose a common physical width for every strip. It suffices to
know the information estimates for the actual three-dimensional
spins on the far rim, with a flat retained record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

variable {H : ℕ}

theorem line_cost (he : 0 < ε) (hH : 0 < H) :
    ∃ L : ℕ, 32 ≤ L ∧ 4 * H ≤ L ∧
      ∀ᶠ n in atTop, LineCost n (n/L) (n/H) ε := by
  let s := 1/(8*(H:ℝ))
  obtain ⟨b,hb,h⟩ := Chart.slit free_at_chi s (ε^2/4)
    (by unfold s; positivity) (by positivity)
  obtain ⟨L₀,h₀⟩ := exists_nat_ge (1/b)
  let L := L₀+32+4*H
  have hL : 1 ≤ b*L := (div_le_iff₀' hb).mp
    (h₀.trans (Nat.cast_le.mpr (by unfold L; omega)))
  have hr : Tendsto (fun n : ℕ => 4*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  refine ⟨L,by unfold L; omega,by unfold L; omega,?_⟩
  filter_upwards [hr.eventually h,(Nat.tendsto_div_const_atTop hH.ne').eventually
    (eventually_gt_atTop 0)] with n h₁ hv i k hik a d J P Q hJ hP hloc hsep
  have h₂ : s * (4*(n:ℝ)) ≤ ((n/H:ℕ):ℝ) := near_scale hH hv
  have h₃ {z : ℤ} (hz : |z-d| ≤ 4*((n/L:ℕ):ℤ)) :
      |(z:ℝ)-d| ≤ b*(4*(n:ℝ)) := by
    refine le_trans ?_ (narrow_scale hb hL n)
    simpa only [Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
      (Int.cast_le (R := ℝ)).mpr hz
  refine h₁ i k hik a d J P Q hJ (fun x hx => ?_) (fun x hx y hy hz => ?_)
    (fun x hx y hy => ?_)
  · obtain ⟨ha,hb',hc⟩ := hP x hx
    refine ⟨ha,h₃ hb',?_⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Equator.Arm.Opening.Guard.mem_box.mp hc
  · rw [← dist_eq_norm] at hz
    exact (hloc x hx y hy (hz.trans h₂)).imp_right h₃
  rw [← dist_eq_norm]
  exact h₂.trans (hsep x hx y hy)

theorem widths (he : 0 < ε) :
    ∃ m H L : ℕ, 32 ≤ L ∧ ∀ᶠ n in atTop,
      (m+1)*(2*(n/H))+1 ≤ n ∧ 4*(n/L) ≤ n/H ∧
        TipCost m (n/H) ε ∧ LineCost n (n/L) (n/H) ε := by
  obtain ⟨m,hm⟩ := tip_cost he
  let H := (m+1)*2+1
  have hH : 0 < H := Nat.succ_pos _
  obtain ⟨L,hL,h₁,h₂⟩ := line_cost he hH
  have ht := Nat.tendsto_div_const_atTop hH.ne'
  refine ⟨m,H,L,hL,?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually hm,h₂] with n hu hv hw
  exact ⟨end_scale hu,inner_scale hH h₁ n,hv,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end

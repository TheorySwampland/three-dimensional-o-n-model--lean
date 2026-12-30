module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! One noisy panel shields a cube after observations on any fixed
number of sheets. The clearance and the precision are independent of
the volume and of the temperature in the mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical Equator.Window
open Equator.Window.Ramp (Panel truth sites ball Gap Ready ratio choose_ratio)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Window.Bridge (in_cube)
open Equator.Prior.Sheet (Thin Covered window window_core cube_mono)
open Detect (Coupling Row)
open Detect.Window.Ramp.Shell (Origin)
open Stress.Fixed.Construction.Displacement.Report

theorem relay (htw : Current.BoundedTwist) (k : ℕ) (b ε : ℝ) (hε : 0 < ε) :
    ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : State) [Coupling β],
      Row β ν → (r:ℝ) * Thermal.m β ≤ 1 → ∀ (c : Site) (J Λ : Finset Site) (σ : SpinConfiguration 2),
      Covered k b J → move c (box (20*r)) ⊆ Λ →
      ∃ Y : Panel, Y.Fits (move c (box (2*r)) \ move c (box r)) L ∧
        (∀ x ∈ Y.support, ∀ y ∈ J, d * r ≤ ‖x - y‖) ∧
        ∀ P Q U : Finset Site, P ⊆ move c (box r) → Disjoint Q (move c (box (2*r))) →
          window c r ⊆ U → neighborhood U ⊆ Λ → J ⊆ U → Q ⊆ U →
          cmi (Ramp.Shell.H (volumeLaw β Λ 0 σ) (boxSum ν r) U) (truth P)
            (truth J ∪ Y.read) (truth Q) ≤ ε := by
  classical
  obtain ⟨o⟩ := Origin.choose htw
  obtain ⟨Z,hZ⟩ := relayed htw o (40000 * (|b|+1) * k) (by positivity)
  have hlim : Tendsto (fun x : ℝ => o.d.limit x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop o.d.pos)
  obtain ⟨x,hx,hz,hxe⟩ := ((eventually_ge_atTop o.d.H).and
    ((eventually_ge_atTop Z).and (hlim.eventually_le_const hε))).exists
  have h2 : 2 ≤ x := o.d.two.trans hx
  have hx' : 0 < x := by linarith
  refine ⟨(2*x)^o.d.p,min 1 ((2*x)^(-(4*o.a.β))),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ⌈(2*x)^(4*o.d.p)⌉₊,eventually_gt_atTop 0] with r hr hr₀
  intro β ν _ hν hmass c J Λ σ hJ hΛ
  have hr' : (2*x)^(4*o.d.p) ≤ (r:ℝ) := Nat.ceil_le.mp hr
  have hxr : x ≤ (r:ℝ) := (show x ≤ 2*x by linarith).trans
    ((le_self_pow₀ (by linarith) (by have := o.d.degree; omega)).trans hr')
  obtain ⟨n,hn,hn'⟩ := choose_ratio hx' hxr
  have h1 : 1 ≤ ratio r n := by linarith
  have hm : ratio r n ^ (4*o.d.p) ≤ (r:ℝ) :=
    (pow_le_pow_left₀ (by linarith) hn'.le _).trans hr'
  have he : Ready o.d r (full c r).width (ratio r n) := ⟨hx.trans hn,
    (pow_le_pow_right₀ h1 (by omega)).trans hm,by rw [full_width]; simpa using h1⟩
  have hT : Thin (J ∩ window c r) (40000 * (|b|+1) * k) := (hJ.mono inter_subset_left).thin
  obtain ⟨t⟩ := hZ β ν hν σ hmass hr₀ hΛ inter_subset_right hT (full c r)
    sdiff_subset he (hz.trans hn) hm
  have hY : t.Y.support ⊆ move c (box (2*r)) \ move c (box r) := by
    rw [← full_band]
    exact t.fits.1.trans (t.inside.trans (full c r).middle_band)
  refine ⟨t.Y,⟨hY,fun i hi => ⟨(t.fits.2 i hi).1,(t.fits.2 i hi).2.trans
    (pow_le_pow_left₀ (by linarith) hn'.le _)⟩⟩,?_,?_⟩
  · intro z hzy y hy
    rw [← dist_eq_norm]
    by_cases hN : y ∈ window c r
    · have h₀ := t.away z (t.fits.1 hzy) y (mem_union_left _ (mem_inter.mpr ⟨hy,hN⟩))
      have hc : (2*x)^(-(4*o.a.β)) ≤ ratio r n ^ (-(4*o.a.β)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hn'.le (by linarith [o.a.pos])
      have hd := mul_le_mul_of_nonneg_right ((min_le_right 1 _).trans hc) (Nat.cast_nonneg r)
      exact hd.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans h₀)
    have h₁ := in_cube.mp (mem_sdiff.mp (hY hzy)).1
    have h₂ : ((7*r:ℕ):ℝ) < dist y c := lt_of_not_ge fun h => hN (in_cube.mpr h)
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg r)).trans ?_
    push_cast at h₁ h₂
    linarith [dist_triangle y z c,dist_comm y z]
  intro P Q U hp hq hu hne hj hqu
  have hμ := Detect.Window.Ramp.Budget.Density.in_region (β := β) σ hne
  have hf : sites (truth Q) ⊆ U \ move c (box (2*r)) := by
    rw [Ramp.sites_truth]
    exact fun i hi => mem_sdiff.mpr ⟨hqu hi,disjoint_left.mp hq hi⟩
  refine (localize hμ hr₀ hu hj hp (hY.trans sdiff_subset) hf).trans
    (t.error.trans (le_trans ?_ hxe))
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx' _)
    (Real.rpow_le_rpow hx'.le hn o.d.pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end

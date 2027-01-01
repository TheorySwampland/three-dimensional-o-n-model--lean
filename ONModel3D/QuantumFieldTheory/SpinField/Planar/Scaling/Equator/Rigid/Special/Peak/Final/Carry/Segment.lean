module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Integrate the mixed response along the path. The
derivative of the error only needs a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

theorem integrate_error {f g : ℝ → ℝ} {K : ℝ} (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ∃ e, HasDerivAt f (g u + e) u ∧ |e| ≤ K) :
    |f 1 - f 0 - ∫ u in (0:ℝ)..1, g u| ≤ K := by
  let G (u : ℝ) := g (max 0 (min u 1))
  have hG : Continuous G := hg.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun _ =>
      ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : G u = g u := by
    unfold G; rw [min_eq_left hu.2,max_eq_right hu.1]
  choose! e hh hk using hd
  let H (u : ℝ) := f u - ∫ z in (0:ℝ)..u, G z
  have hH (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt H (e u) (Icc 0 1) u := by
    have hp := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 u)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
    exact (((hh _ hu).sub hp).congr_deriv (by rw [he _ hu]; ring)).hasDerivWithinAt
  have hs := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hH
    (fun u hu => (Real.norm_eq_abs _).le.trans (hk u hu))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hi : (∫ u in (0:ℝ)..1, G u) = ∫ u in (0:ℝ)..1, g u :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one]; exact fun u => he u)
  simp only [H,intervalIntegral.integral_same,hi,sub_zero,Real.norm_eq_abs,abs_one,mul_one] at hs
  rwa [sub_right_comm] at hs

theorem raw_continuous
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) (t : ℝ) :
    ContinuousOn (rawMoment F w t s h x) (Icc (0:ℝ) 1) := by
  obtain ⟨hl,hb⟩ := Continuity.geometry
    (continuous_const (y := t)) (continuous_const (y := s)) (continuous_const (y := x))
    (show Continuous (fun u : Icc (0:ℝ) 1 => u.val) from continuous_subtypeVal) (fun _ => hs) hh (fun _ => hp)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_const.mul
    (Continuity.response hν hρ hA (cut_smooth w.f).continuous (cut_compact hf) hl hb w.u w.v z))

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Outer
import Mathlib.Tactic.Linarith

/-! Translate only the outer cutoff. The transition parameter
is bounded at every time, so the differentiated sources have
a single compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Source.Lattice (Window)
open Equator.Quiet.Profile (codim gain)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero cut_one cut_compact)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Adjustment

variable {F : Frame} {A : Observable} {u : ℝ} {c : Point 2} {W L a : Point 2 → ℝ} {w : Window}

def offset (c : Point 2) (u : ℝ) := smoothTransition u • c

def velocity (c : Point 2) (u : ℝ) := deriv smoothTransition u • c

def mask (w : Window) (c : Point 2) (u : ℝ) := Single.window w (offset c u)

def slope (w : Window) (c : Point 2) (u : ℝ) (y : Point 2) :=
  fderiv ℝ (cut w.f) (y + offset c u) (velocity c u)

theorem offset_bound (c : Point 2) (u : ℝ) : ‖offset c u‖ ≤ ‖c‖ := by
  rw [offset,norm_smul,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)

theorem mask_curve (hw : 0 < w.f) (c : Point 2) : Curve (mask w c) (slope w c) := by
  have ho : Continuous (offset c) := smoothTransition.continuous.smul continuous_const
  have hv : Continuous (velocity c) :=
    ((smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).smul continuous_const
  have hc : Continuous (fun p : ℝ × Point 2 => p.2 + offset c p.1) :=
    continuous_snd.add (ho.comp continuous_fst)
  refine ⟨(cut_smooth w.f).continuous.comp hc,
    (((cut_smooth w.f).continuous_fderiv (by simp)).comp hc).clm_apply (hv.comp continuous_fst),
    ?_,Metric.closedBall 0 (4*w.f+‖c‖),isCompact_closedBall ..,?_⟩
  · intro t y
    have ht : HasDerivAt (offset c) (velocity c t) t :=
      (((smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt).smul_const c
    exact ((cut_smooth w.f).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (ht.const_add y)
  intro t y hy
  have hz : y+offset c t ∉ tsupport (cut w.f) := by
    refine fun h => hy ?_
    have hs := closure_minimal (t := Metric.closedBall 0 (4*w.f))
      (show Function.support (cut w.f) ⊆ _ from fun x hx => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact (lt_of_not_ge fun he => hx (cut_zero hw he)).le))
      Metric.isClosed_closedBall h
    rw [Metric.mem_closedBall,dist_zero_right] at hs ⊢
    have he := norm_sub_le (y+offset c t) (offset c t)
    rw [add_sub_cancel_right] at he
    exact he.trans (add_le_add hs (offset_bound ..))
  exact ⟨by have he := image_eq_zero_of_notMem_tsupport hz; exact he,by rw [slope,fderiv_of_notMem_tsupport ℝ hz]; rfl⟩

end Adjustment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

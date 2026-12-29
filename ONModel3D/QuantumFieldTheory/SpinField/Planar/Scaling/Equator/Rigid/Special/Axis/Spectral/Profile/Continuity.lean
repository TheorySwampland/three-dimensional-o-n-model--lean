module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Profile.Definition

/-! # Joint continuity in the shape and the centre -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ} {C δ a s u : ℝ}

open Filter
open scoped Topology

theorem profile_continuous (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℝ → ℂ)
    (_hδ : 0 < δ) (hC : 0 < C)
    (h : ∀ a : ℝ, |a| < δ → ∀ s : ℝ, ContinuousAt (Function.uncurry F) (a,s) ∧
      ‖F a s‖ ≤ C/(1+Real.exp s)^k)
    {a s : ℝ} (ha : |a| < δ) : ContinuousAt (Function.uncurry (profile q F)) (a,s) := by
  let W (p : ℝ × ℝ) (t : ℝ) := F p.1 (p.2+t)
  have hc (p : ℝ × ℝ) (hp : |p.1| < δ) : Continuous (W p) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (h p.1 hp (p.2+t)).1.comp (f := fun y => (p.1,p.2+y)) (by fun_prop)
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,s), |p.1| < δ ∧ |p.2-s| < 1 := by
    have hh : ContinuousAt (fun p : ℝ × ℝ => |p.2-s|) (a,s) := by fun_prop
    exact ((show ContinuousAt (fun p : ℝ × ℝ => |p.1|) (a,s) by fun_prop).eventually
      (gt_mem_nhds ha)).and (hh.eventually (gt_mem_nhds (by simp)))
  have hb (p : ℝ × ℝ) (hp : |p.1| < δ) (hs : |p.2-s| < 1) :=
    shifted_bound k hC.le hs (fun t => (h _ hp t).2)
  have hu : |s-s| < 1 := by simp
  have ht : ContinuousAt (fun p : ℝ × ℝ => spectral q (W p) 0) (a,s) := by
    refine spectral_tendsto hq hk (C * Real.exp (|s|+1)^k)
      (hv.mono fun p hp => ⟨hc p hp.1,hb p hp.1 hp.2⟩)
      (hc (a,s) ha) (hb (a,s) ha hu) (fun t => ?_)
    exact (h a ha (s+t)).1.comp (x := (a,s)) (f := fun p : ℝ × ℝ => (p.1,p.2+t)) (by fun_prop)
  refine ((show ContinuousAt (fun p : ℝ × ℝ => Real.exp (q*p.2/2)) (a,s)
    by fun_prop).smul ht).congr ?_
  filter_upwards [hv] with p hp
  symm
  exact congrArg (fun Z => Real.exp (q*p.2/2) • Z)
    (shifted_eq hq hk (F p.1) hC.le (continuous_iff_continuousAt.mpr (fun t =>
      (h p.1 hp.1 t).1.comp (show ContinuousAt (fun y => (p.1,y)) t by fun_prop)))
      (fun t => (h _ hp.1 t).2) p.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

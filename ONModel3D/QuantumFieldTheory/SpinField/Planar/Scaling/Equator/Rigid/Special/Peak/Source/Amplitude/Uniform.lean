module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Passage
import Mathlib.Tactic.Linarith

/-! A real estimate on a whole interval of continuum amplitudes
transfers to all lattice amplitudes simultaneously. This is used
only at a fixed separation before passing to the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Optics (window)
open Expansion (affine response curve)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C B H : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f L : Point 2 → ℝ}

def lattice (F : ℕ → Frame) (a l : ℕ → ℝ) (f L : Point 2 → ℝ) (y : Point 2)
    (i : ℕ) :=
  response (F i) (a i) (l i) (l i) (atSite F y i) (window f i) (window f i) L

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem varying (hB : 0 < B) (hf : Input B H f L y) (hy : y ≠ 0) :
    Lattice.Varying u (Icc (-(1/2:ℝ)) (1/2))
      (lattice F a l f L y) (curve A φ f f L y) := by
  intro t _ s hs
  have hz := Surface.sites h hρ hf.continuous hy
  let p (r : ℝ) := affine f f (r/2)
  have hp : ContDiff ℝ 1 (Function.uncurry p) :=
    (hf.smooth.comp contDiff_snd).add
      ((contDiff_fst.div_const _).mul (hf.smooth.comp contDiff_snd))
  obtain ⟨hs',he⟩ := tendsto_nhdsWithin_iff.mp hs
  have ho : Tendsto (0 : ℕ → Point 2) u (𝓝 0) := tendsto_const_nhds
  have hb : Tangent.Base u F (atSite F y) (2*B) (Surface.follow p s) (p t) := by
    refine ⟨?_,Surface.tracks h.setup.large hp.continuous hs',
      Surface.varies h.setup.large hp hs' ho,Surface.varies h.setup.large hp hs' hz.center⟩
    filter_upwards [he] with i hi
    have hc : Continuous (p (s i)) :=
      hp.continuous.comp (continuous_const.prodMk continuous_id)
    exact Surface.applied (by linarith only [hB]) hc.measurable
      (hf.field (Expansion.half_mem (abs_le.mpr hi))) i
  refine (Tangent.convergence h A hz hb).congr fun i => ?_
  unfold p
  rw [Surface.follow,Surface.window_affine]
  rfl

theorem uniform (hB : 0 < B) (hf : Input B H f L y) (hy : y ≠ 0)
    {V D : ℝ} (hd : ∀ t : ℝ, |t| ≤ 1/2 → |curve A φ f f L y t - V| ≤ D) :
    ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1/2 → |lattice F a l f L y i t - V| ≤ D+1 := by
  have ht := (varying h A hρ hB hf hy).uniform h.setup.large isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ one_pos] with i hi t ht
  have he := (hi t (abs_le.mp ht)).le
  rw [dist_comm,Real.dist_eq] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add he (hd t ht)).trans_eq (add_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core
import Mathlib.Tactic.Linarith

/-! At fixed spatial cutoff the repeated prediction is continuous in
finitely many word probabilities. At the stationary law the cutoff
can then be removed by Hilbert space convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project cubes)
open Meet.Reading.Orbit (step source)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows follows_expand)
open Chain.Scale.Report.Gain
open scoped Classical Topology
open UniqueCFT.Report (Law)
open Meet.Taylor (table kernel)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {p : Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : Lower p κ) (f : Word A N → ℝ)
    {σ : Type*} {l : Filter σ} {S : σ → ℕ} {q : σ → ℕ → Letters A}
    (hq : ∀ t j, Lower (q t j) κ)

omit [Nonempty A] in
theorem finite (hw : ∀ j, Words l (fun t => q t j) p) {s : ℕ} (hs : N ≤ s)
    (j : ℕ) (x : Word A s) :
    Tendsto (fun t => clipped hc hκ (hq t) hs f j x) l
      (𝓝 (clipped hc hκ (fun _ => hp) hs f j x)) := by
  induction j generalizing x with
  | zero => exact tendsto_const_nhds
  | succ j ih =>
    let V := box (Tree.combine s m)
    let R := kernel (Meet.Terminal.support hc s)
    have hmass : Tendsto (fun t => ((table (q t j) (positive (hq t j) hκ) V).bind R).mass x)
        l (𝓝 (((table p (positive hp hκ) V).bind R).mass x)) := by
      simp only [Law.bind_mass,Law.mean]
      exact tendsto_finsetSum _ fun y _ => (hw j V y).mul_const _
    have hx := ((table p (positive hp hκ) V).bind R).positive x
    simp only [clipped,Variation.iterate,Variation.predict,Law.mean,Law.posterior_mass]
    refine tendsto_finsetSum _ fun y _ => ?_
    exact (((hw j V y).mul_const _).div hmass hx.ne').mul (ih _)

theorem fixed (hk : K.push p = p) (hs : ∀ t, N ≤ S t) (ht : Tendsto S l atTop) (j : ℕ) :
    Tendsto (fun t => (Hilbert.tests p).expand (box (S t))
      (clipped hc hκ (fun _ => hp) (hs t) f j)) l
      (𝓝 ((step hk ^ j) ((Hilbert.tests p).expand (box N) f))) := by
  induction j with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    exact tendsto_const_nhds.congr fun t =>
      (Hilbert.tests p).expand_refine (Critical.Cut.box_subset (hs t)) f
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    let g := (step hk ^ j) ((Hilbert.tests p).expand (box N) f)
    have hg : g ∈ Meet.Reading.Orbit.core hk := Submodule.subset_span ⟨j,box N,f,rfl⟩
    have hh := (Meet.Reading.Orbit.converge hk (Meet.Reading.Orbit.stable hk hg)).comp
      ((tendsto_add_atTop_nat 1).comp ht)
    have e (n : ℕ) : cubes.box (n+1) = box n := rfl
    simp only [Function.comp_def,e] at hh
    have ht₁ := tendsto_iff_dist_tendsto_zero.mp ih
    have ht₂ := tendsto_iff_dist_tendsto_zero.mp hh
    have ha := ht₁.add ht₂
    rw [add_zero] at ha
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) ha)
    simp only [dist_eq_norm]
    rw [norm_sub_rev,norm_sub_rev _ g,norm_sub_rev _ (step hk g)]
    have ha := Spatial.project_le (positive hp hκ) (positive hp hκ) hk
      (Critical.Cut.box_subset (Tree.le_combine (S t) m)) (Meet.Terminal.support hc (S t))
      (clipped hc hκ (fun _ => hp) (hs t) f j) g
    simp only [clipped,Variation.iterate,step,source] at ha ⊢
    exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end

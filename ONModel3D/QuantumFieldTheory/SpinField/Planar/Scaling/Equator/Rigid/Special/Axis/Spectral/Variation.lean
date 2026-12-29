module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation.Pair

/-! # Uniform smallness of the first and second variations of the cost difference -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation

open MeasureTheory Set

variable {q r : ℝ}

open Filter
open scoped Topology ContDiff

variable {σ : Measure ℝ} {C ε : ℝ} {g : ℝ → ℝ}

theorem small (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {A S : ℝ → ℝ}, ContDiff ℝ 2 A → ContDiff ℝ 2 S → ∀ t,
      |S t| ≤ 1 → |deriv S t| ≤ 1 → |deriv (deriv S) t| ≤ 1 →
      |A t| < δ → |deriv A t| < δ → |deriv (deriv A) t| < δ →
      let D := fun z => cost q h g (A z) (S z) - cost q h g 0 (S z)
      |deriv D t| ≤ ε ∧ |deriv (deriv D) t| ≤ ε ∧
        DifferentiableAt ℝ D t ∧ DifferentiableAt ℝ (deriv D) t := by
  obtain ⟨r,hr,hf,hp⟩ := path hq hg hc h
  obtain ⟨δ,hδ,hδr,hd⟩ := uniform_pair h hr hf hε
  refine ⟨δ,hδ,?_⟩
  intro A S ha hs t ht ht' ht'' hu hu' hu''
  let D := fun z => cost q h g (A z) (S z) - cost q h g 0 (S z)
  have hi := hp ha hs t (hu.trans_le hδr)
  have hz (z : ℝ) := hp (A := fun _ => 0) contDiff_const hs z (by simpa using hr)
  have he := hi.1.sub (hz t).1
  have hv : deriv D =ᶠ[𝓝 t] deriv (fun z => cost q h g (A z) (S z)) -
      deriv (fun z => cost q h g 0 (S z)) := by
    filter_upwards [ha.continuous.continuousAt.abs.eventually
      (gt_mem_nhds (hu.trans_le hδr))] with u hau
    rw [Pi.sub_apply,(hp ha hs u hau).1.deriv,(hz u).1.deriv]
    exact ((hp ha hs u hau).1.sub (hz u).1).deriv
  have hh := (hi.2.sub (hz t).2).congr_of_eventuallyEq hv
  refine ⟨?_,?_,he.differentiableAt,hh.differentiableAt⟩
  · erw [he.deriv]
    simpa only [deriv_const'] using (hd _ _ _ _ _ _ ht ht' ht'' hu hu' hu'').1
  rw [hh.deriv]
  simpa only [deriv_const'] using (hd _ _ _ _ _ _ ht ht' ht'' hu hu' hu'').2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Variation

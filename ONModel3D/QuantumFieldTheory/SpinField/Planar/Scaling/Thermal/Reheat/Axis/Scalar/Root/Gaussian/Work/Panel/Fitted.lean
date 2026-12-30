module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Weighted

/-! Compare the full and retained tables at each thermal anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)
open Response
open Selection.Observation.Estimate.Discrete.Change
open Response.Annulus (Budget)
open Equator.Trace.Source.Local.Report.External.Shell (Panel localSize positioned)
open Equator.Trace.Source.Local.Report.External (carrier)

variable {τ : ℝ}
structure Available (τ : ℝ) (s : Panel) (D : ℝ) (L : ℕ) : Prop extends Valid τ s where
  setting : Detect.Mesh.Chain.Marked.Setting τ s.ν s.W s.z s.N.k s.n s.h D L
  motion : Response.Probe.MotionAt L
  localBound : localSize s.N.k s.m s.M ≤ L
  scope : 2 * Price.span s.d ≤ Real.exp L / 32

variable {s : Panel} {D : ℝ} {L : ℕ}

theorem Available.row (hs : Available τ s D L) (j : s.Label) (l : Fin s.m → Fin 2) (c : ℝ) :
    ∃ f, Budget f (5*s.E) ∧ ∀ η E, f η ≤ E → s.Row j l c L η E := by
  by_cases hj : s.base.pos j ∈ carrier s.d
  · let T (η : Height.Label) := {s.view η with root := j}
    have ht : s.Crop j (Function.Embedding.refl _) T :=
      fun _ => ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun i _ => ⟨i,rfl⟩⟩
    obtain ⟨f,hf,h₁⟩ := hs.toValid.centerTV hj ht
    obtain ⟨I,hI,e,U,hu,hsize⟩ := hs.toValid.crop j
    obtain ⟨g,hg,h₂⟩ := hs.toValid.centerTV hj hu
    have hw := hs.toValid.localTV hj hu
    refine ⟨_, ((hf.add hg).add hw).mono (by linarith), ?_⟩
    intro η E hE _
    have h₃ : f η ≤ E := by linarith only [hE, hg.nonneg η, hw.nonneg η]
    have h₄ : g η ≤ E := by linarith only [hE, hf.nonneg η, hw.nonneg η]
    have h₅ := (le_add_of_nonneg_left ((hf.add hg).nonneg η)).trans hE
    have he : j = e (U η).root := (hu η).root
    refine ⟨fun δ hδ => (h₁ η δ hδ).trans h₃, I,hI,U η,e,he,
      ⟨?_,h₅,fun δ hδ => (h₂ η δ hδ).trans h₄⟩, ?_⟩
    · rw [← he]
      exact hu η
    exact Work.External.weighted hs.setting hs.length
      (positioned (hs.toValid.phaseIn η) hs.lattice hs.fraction hs.toValid.size hs.positive
        hs.length hs.points hs.scope)
      (hu η) (hsize.trans hs.localBound) hs.motion l c
  · refine ⟨_, Budget.zero (mul_nonneg (by norm_num) hs.nonneg), ?_⟩
    intro η E _ h
    rw [s.pos] at h
    exact (hj h).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External.Shell
end

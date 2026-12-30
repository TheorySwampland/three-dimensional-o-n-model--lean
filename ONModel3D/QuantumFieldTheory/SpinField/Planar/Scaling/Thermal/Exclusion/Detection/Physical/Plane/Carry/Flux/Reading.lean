module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Cost

/-! Compare a small step with an annular stress insertion. The
identity is tested at one plane per aperture, and the enclosing
radius of that plane may be an arbitrary fixed multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open Stress.Fixed.Shell (mirror_smul)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (rescale shell_scale shell_linear stencil_price)
open Wall.Separation.Patch.Analytic.Parallel.Experiment renaming Window → Cutoff
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}
variable {u : ℝ}

def defect (N : ι → ℕ) (u : ℝ) (T : Fin 3 → ι → Probe) (X : ι → Probe)
    (s : ℝ) (f : Point 2 → ℝ) (z : ℝ × ι) : Probe :=
  step z.1 (N z.2) 2 (X z.2) - localAction N u T X s f z.2

def Reflected (l : Filter ι) (N : ι → ℕ) (u : ℝ) (T : Fin 3 → ι → Probe) (X : ι → Probe) : Prop :=
  ∃ L > (0:ℝ), ∃ D > (0:ℝ), ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ f, Annular s L f ∧
    ∃ q ∈ Set.Icc s (D*s), Invisible (steps l) (N ∘ Prod.snd) q (defect N u T X s f)

theorem Reflected.scale (h : Reflected l N 1 T X) (hu : 0 < u) :
    Reflected l N u (rescale u T) X := by
  simpa only [Reflected,Invisible,defect,shell_scale hu] using h

theorem defect_linear (a : ℝ) (z : ℝ × ι) :
    defect N u T (fun i => a • X i) s f z = a • defect N u T X s f z := by
  unfold defect step QFTInfra.LatticeMaximalCorrelation.incr
  rw [shell_linear,QFTInfra.LatticeMaximalCorrelation.shift_smul,← smul_sub,smul_comm _ a,
    ← smul_sub]

theorem Reflected.linear (h : Reflected l N u T X) (a : ℝ) :
    Reflected l N u T (fun i => a • X i) := by
  obtain ⟨L,hL,D,hD,hs⟩ := h
  refine ⟨L,hL,D,hD,hs.mono fun s hs' => ?_⟩
  obtain ⟨f,hf,q,hq,he⟩ := hs'
  refine ⟨f,hf,q,hq,?_⟩
  unfold Invisible at he ⊢
  simp only [defect_linear,mirror_smul]
  simpa only [mul_zero] using he.const_mul |a|

def Accurate (l : Filter ι) (N : ι → ℕ) (u : ℝ) (T : Fin 3 → ι → Probe) (X : ι → Probe) : Prop :=
  ∀ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ s ∈ Set.Ioo 0 r, ∃ f, Cutoff (s/2) f ∧
    ∀ᶠ z in steps l, prediction (defect N u T X s f z) ⌊r*N z.2⌋₊ ≤ ε

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identify the bridge and the empty crown with the radial coefficients of the given reference field. The static inverse itself fixes the normalization used for the time sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Critical Filter Network
open Network.Flow (Frame Tuning Spectrum Realization Channel radial)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (UnitRadius)
open Mobius.Table (Kit state)
open scoped Classical InnerProductSpace Topology _root_.Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}
    {Q : FieldLaw 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

local notation "K₀" => normalizedKernel Q
local notation "T₀" => radial K₀ Δ F.ratio.val
local notation "V₀" => Flow.reference K₀ Δ k F.protect F.ratio.val
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
set_option maxHeartbeats 2500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 1024

section

variable {V : Flow.Family → ℝ} (s : F.Solvable ι N r o V)

def feedback (j : ℕ) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  Flow.matrix (Flow.bounded fun p => F.release j *
    (s.ladder.form V (j,p) * (F.ratio.val^j)⁻¹))

def hollow (_s : F.Solvable ι N r o V) (j : ℕ) : (Fin 1 → ℝ) →L[ℝ] κ → ℝ :=
  Flow.matrix (Flow.bounded fun p => ∑ i, F.ends.left p.1 i * V (F.vacantChain i j))

def line := sequence (normalization N.vacuum) (feedback s) (hollow s)

end

variable (a : Realization F N (normalizedKernel Q) Δ k f g D)
    (c : Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (s : F.Solvable ι N r o (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    {e : (Fin 1 → ℝ) →L[ℝ] space Q Δ}

include a c in
theorem bridge_reference : feedback s = Channel.coefficient T₀ f g D := by
  funext j
  refine Flow.matrix_ext fun i l => ?_
  rw [feedback,Flow.entry_matrix,Flow.bounded_finite]
  have he : s.ladder.form V₀ (j,i,l) =
      F.rung (j+1) * Flow.entry i l (Channel.coefficient T₀ f g D j) :=
    a.rungs c.inverse s.steady s.pairing j i l
  rw [he]
  refine Eq.trans ?_ (one_mul _)
  conv_rhs => rw [← F.release_rung j]
  ring

include a in
theorem vacuum_reference (he : ∀ i, e (Pi.single i 1) = state K₀ Δ 1) :
    hollow s = vacuumStep T₀ f g D e := by
  funext j
  refine Flow.matrix_ext fun i l => ?_
  rw [hollow,Flow.entry_matrix,Flow.bounded_finite,a.vacant_read,vacuumStep,
    Flow.entry_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have hs (b₁ b₂ : DecidableEq (Fin 1)) :
      @Pi.single (Fin 1) (fun _ => ℝ) (fun _ => inferInstance) b₁ l 1 =
      @Pi.single (Fin 1) (fun _ => ℝ) (fun _ => inferInstance) b₂ l 1 := by
    rw [Subsingleton.elim b₁ b₂]
  exact congrArg (fun x => g ((Channel.rest T₀ f g D ^ j) x) i)
    ((he l).symm.trans (congrArg e (hs _ _)))

include a c s in
theorem vacuum_onto (h : Channel T₀ f g D e (1/2)) :
    Function.Surjective ((normalization N.vacuum).comp (g.comp e)) := by
  refine normalization_onto h _ s.empty ?_
  intro i j
  rw [Flow.bounded_finite,Sum.elim_inl]
  have h₁ : Channel ((1:ℝ) • T₀) f g D e (1/2) := by rwa [one_smul]
  have hv := Flow.Frame.propagator_sum h₁ s.ladder rfl (F.flat o) rfl V₀
    (a.rungs c.inverse s.steady s.pairing) (fun n => by rw [one_pow,mul_one]; rfl) i j
  rw [one_smul] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end

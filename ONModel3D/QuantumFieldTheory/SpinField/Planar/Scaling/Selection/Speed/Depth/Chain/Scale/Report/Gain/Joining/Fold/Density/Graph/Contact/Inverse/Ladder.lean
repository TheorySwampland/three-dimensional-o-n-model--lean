module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Rungs
import Mathlib.Tactic.Ring

/-! Recover each released propagator coefficient at the common table. The only difference between the vacuum and point ladders is the explicit scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Critical Filter Network
open Network.Flow (Frame Wide Tuning Realization Channel radial Weight)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical InnerProductSpace Topology _root_.Ring

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}
    {Q : FieldLaw 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

local notation "K₀" => normalizedKernel Q
local notation "T₀" => radial K₀ Δ F.ratio.val
local notation "V₀" => Flow.reference K₀ Δ k F.protect F.ratio.val
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
variable (a : Realization F N (normalizedKernel Q) Δ k f g D)
    (c : Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (s : F.Solvable ι N r o (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    {e : (Fin 2 → ℝ) →L[ℝ] space Q Δ}

open Boundary (level slice ladder)

section

variable {V : Flow.Family → ℝ} (b : F.Solvable ι N r o V)
    (β : F.Quantity o ℕ) (hβ : β.weight = Weight.one)

theorem ladder_entry (u : Wide) (j : ℕ) (i l : κ) :
    Flow.entry i l (F.release j • Flow.matrix
      (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder b β hβ).map o)))) =
      F.release j * (b.ladder.form V (j,i,l) * β.form V j) := by
  rw [map_smul,smul_eq_mul,Flow.entry_matrix,Boundary.level_apply,Boundary.slice_apply]
  have h := (Boundary.ladder b β hβ).eval.self_of_nhds u ((i,l),j)
  rw [b.steady u,show (Boundary.ladder b β hβ).weight = Weight.one by rfl,
    Weight.one_level,mul_one] at h
  rw [h]
  rfl

end

include a c in
theorem ladder_base (β : F.Quantity o ℕ) (hβ : β.weight = Weight.one)
    (b : ℝ) (hb : ∀ n : ℕ, β.form V₀ n = (F.ratio.val^n)⁻¹ * b^(n+1))
    (u : Wide) (j : ℕ) :
    F.release j • Flow.matrix (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder s β hβ).map o))) =
      Channel.coefficient (b • T₀) f g D j := by
  refine Flow.matrix_ext fun i l => ?_
  rw [ladder_entry,hb,Channel.coefficient_smul,map_smul,smul_eq_mul]
  have he : s.ladder.form V₀ (j,i,l) =
      F.rung (j+1) * Flow.entry i l (Channel.coefficient T₀ f g D j) :=
    a.rungs c.inverse s.steady s.pairing j i l
  rw [he]
  refine Eq.trans ?_ (one_mul _)
  conv_rhs => rw [← F.release_rung j]
  ring

include a c in
theorem ladder_point (u : Wide) (j : ℕ) :
    F.release j • Flow.matrix (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map o))) =
      Channel.coefficient (F.ratio.val^Δ • T₀) f g D j :=
  ladder_base a c s s.climb rfl (F.ratio.val^Δ)
    (Flow.Frame.climb_form a.fit a.sound a.geometry.pair s.steady a.paid.long s.long s.long') u j

include a c in
theorem ladder_vacuum (u : Wide) (j : ℕ) :
    F.release j • Flow.matrix
      (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder s (F.flat o) rfl).map o))) =
      Channel.coefficient T₀ f g D j := by
  simpa only [one_smul] using ladder_base a c s (F.flat o) rfl 1
    (fun n => by rw [one_pow,mul_one]; rfl) u j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end

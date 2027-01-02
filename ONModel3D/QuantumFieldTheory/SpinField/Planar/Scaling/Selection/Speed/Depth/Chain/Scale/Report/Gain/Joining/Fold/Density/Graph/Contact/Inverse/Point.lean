module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
import Mathlib.Tactic.Ring

/-! At the physical base table the point column has the same power of the scaled remainder as the shell index. Its point factor already contains the full change of unit. -/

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

open Boundary (level slice anchor)
open Stress.Fusion.Odd

include a in
theorem anchor_entry (u : Wide) (j : ℕ) (i : κ) (d : Fin 2) :
    Flow.entry i d ((1/2:ℝ)^j • Flow.matrix
      (Boundary.level _ j (Boundary.slice _ u ((Boundary.anchor s).map o)))) =
      (F.ratio.val^Δ)^j * g ((Channel.rest T₀ f g D ^ j)
        (F.pointFactor N Δ • Magnet.state K₀ Δ d)) i := by
  rw [map_smul,smul_eq_mul,Flow.entry_matrix,Boundary.anchor_base s a.paid,
    ← a.point_read,Finset.mul_sum,Finset.mul_sum]
  have h₁ : (1/2:ℝ)^j * 2^j = 1 := by rw [← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow]
  have h₂ := mul_inv_cancel₀ (pow_ne_zero j F.ratio.property.ne')
  have hg := Flow.Frame.climb_geometric a.fit a.sound a.geometry.pair s.steady
    a.paid.long s.long s.long' j
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (F.geometric s.climb rfl).form V₀ j = _ from hg,Flow.Frame.puff]
  refine Eq.trans ?_ ((congrArg (· * _) (show (1/2:ℝ)^j * 2^j *
    (F.ratio.val^j * (F.ratio.val^j)⁻¹) = 1 by rw [h₁,h₂,one_mul])).trans (one_mul _))
  ring

include a in
theorem anchor_base (he : ∀ d, e (Pi.single d 1) = F.pointFactor N Δ • Magnet.state K₀ Δ d)
    (u : Wide) (j : ℕ) :
    (1/2:ℝ)^j • Flow.matrix (Boundary.level _ j (Boundary.slice _ u ((Boundary.anchor s).map o))) =
      g.comp (((Channel.rest (F.ratio.val^Δ • T₀) f g D)^j).comp e) := by
  refine Flow.matrix_ext fun i d => ?_
  rw [anchor_entry a,Flow.entry_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Channel.rest_smul,smul_pow,_root_.smul_apply,
    map_smul g ((F.ratio.val^Δ)^j),Pi.smul_apply,smul_eq_mul]
  have hs (b₁ b₂ : DecidableEq (Fin 2)) :
      @Pi.single (Fin 2) (fun _ => ℝ) (fun _ => inferInstance) b₁ d 1 =
      @Pi.single (Fin 2) (fun _ => ℝ) (fun _ => inferInstance) b₂ d 1 := by
    rw [Subsingleton.elim b₁ b₂]
  exact congrArg (fun y => (F.ratio.val^Δ)^j * g ((Channel.rest T₀ f g D ^ j) y) i)
    ((he d).symm.trans (congrArg e (hs _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end

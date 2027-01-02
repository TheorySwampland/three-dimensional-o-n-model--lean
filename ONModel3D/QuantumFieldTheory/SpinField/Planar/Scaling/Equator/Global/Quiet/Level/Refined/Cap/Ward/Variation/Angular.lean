module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Arc
import Mathlib.Tactic.Ring

/-! Evaluate the centered angular derivative of a real exterior
generator. Both translations are measured in the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Planar.Recovery.Plane (space)
open Stress.Insertion.Radial (Regular flow)
open Evolution (Source shrink observe difference)
open Ward.Frame (Maps normalized scale)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {Q : FieldLaw 2} {c Δ : ℝ} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s e j) (j₀ : Joint Q)
    {l R : Spacing} {i : Fin 3} {σ d : ℝ} {τ : ℝ → ℝ}
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)

include j₀ in
theorem angular (hl : Regular l.val) (R : Spacing) (x : H) (q : Source Q c) :
    Symmetric (fun t => ⟪x,observe P
      (Frame.path e R (shrink e (regular hl).radius q) t)⟫_ℂ)
      ⟪x,P.map ((-R.val/2) • difference R (regular hl) 0
        (Channel.output s false q.property))⟫_ℂ := by
  let p := Frame.path e R (shrink e (regular hl).radius q)
  let z := Channel.output s false q.property
  have hs : (-1:ℝ) = if (0:Fin 3) = 0 then -1 else 1 := rfl
  have he (t : ℝ) : Frame.half (-t) = -Frame.half t := by
    rw [Frame.half,Frame.half,Real.cos_neg,Real.sin_neg,neg_div]
  have hd := complex P.map x (rate_moved s j₀ hl R hs Frame.half_zero he Frame.half_deriv z)
  rw [show R.val*(-1)*(1/2) = -R.val/2 by ring] at hd
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ q.val (p t).val
      (normalized 0 (-1) R.val (Frame.half t) ∘ scale (radius l)) :=
    (Frame.path_maps e R (shrink e (regular hl).radius q)).mono fun _ ht =>
      (Frame.scaled e (regular hl).radius.1 q.val).then_move ht
  refine hd.congr ?_
  filter_upwards [realize s j₀ e hl R hs Frame.half_zero Frame.half_deriv q.property hp]
    with t ht
  exact congrArg (fun v => ⟪x,P.map v⟫_ℂ) (ht (p t).property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end

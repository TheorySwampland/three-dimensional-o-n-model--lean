module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Displace
import Mathlib.Tactic.NormNum

/-! Spatial invariance on a small arc forces the generator difference
to vanish on the original source. The derivative is taken on both
sides of zero. -/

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
theorem stationary (hl : Regular l.val) (R : Spacing) (hi : i ≠ 0)
    (x : H) (q : Source Q c)
    (h : ∀ t : ℝ, Frame.Short t → ∀ y : Source Q c,
      Maps Δ (shrink e (regular hl).radius q).val y.val (normalized i 1 R.val t) →
      ⟪x,observe P y⟫_ℂ = ⟪x,observe P (shrink e (regular hl).radius q)⟫_ℂ) :
    ⟪x,P.map (difference R (regular hl) i (Channel.output s false q.property))⟫_ℂ = 0 := by
  let w := shrink e (regular hl).radius q
  let p := Frame.shift e i R w.val
  let z := Channel.output s false q.property
  have hs : (1:ℝ) = if i = 0 then -1 else 1 := (ite_eq_right hi).symm
  have hd := complex P.map x
    (rate_moved s j₀ hl R hs (τ := id) rfl (fun _ => rfl) (hasDerivAt_id (0:ℝ)) z)
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ q.val (p t)
      (normalized i 1 R.val t ∘ scale (radius l)) :=
    Frame.short.mono fun _ ht => (Frame.scaled e (regular hl).radius.1 q.val).then_move
      (Frame.shift_maps e hi R w.val ht)
  have hc : ∀ᶠ t in 𝓝 (0:ℝ),
      ⟪x,P.map (moved s j₀ l R i 1 id z t)⟫_ℂ = ⟪x,observe P w⟫_ℂ := by
    have hg := realize s j₀ e hl R hs (τ := id) rfl (hasDerivAt_id (0:ℝ)) q.property hp
    filter_upwards [Frame.short,Frame.shift_far e hi R w,hg] with t ht hf hh
    rw [← hh hf]
    exact h t ht ⟨_,hf⟩ (Frame.shift_maps e hi R w.val ht)
  have hz := hd.zero (hc.mono fun _ ht => ht.trans hc.self_of_nhds.symm)
  rw [mul_one,mul_one,map_smul,← Complex.coe_smul,inner_smul_right] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr R.property.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end

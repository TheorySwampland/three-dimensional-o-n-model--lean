module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Value

/-! Each actual station reads the same signed law at every intermediate radius of a rod. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mixed (Graph)
open Mark (negative)
open Letter.Period.Magnetic (N)
open Registration
open Registration.Arm (Anchor)
open scoped Classical

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {F : Frame κ} {b : Mark.Book κ}
    {c : κ → Label b.lo b.hi →₀ ℝ} {v : κ → Mobius.Table.Outside →₀ ℝ}
    (hF : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hr : b.right = averaged s.system s.orthogonal e v)
    {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (hk : Mark.Keeps L negative) (hD : ∀ y, Mark.gram F L (D y) = y)
    {M : Model F} {K H τ : ℝ} {t : Spacing} {n : ℕ}

include hF hc hr hk hD

theorem stream_sign {I : Type} {u : I → Atlas.Space} {x : I} {r : ℝ}
    (h₀ : Patch.Ready M K t) (hk₀ : K = 4*M.radius) (z : Anchor (u x))
    (o : Patch.Station M u x H) (d : Arm.Rod M K r n)
    (hh : M.guard*(M.radius*(32*(F.ratio.val^n*r))) ≤ 1/8)
    (hsmall : K*(F.ratio.val^n*r) ≤ 1/4) (price : Arm.Conditions M τ) (δ : ℝ)
    (ho : ∀ g, o.read g = g.value z.pole b L D F) (y : N Graph) (j : ℤ) :
    Patch.stream h₀ hk₀ z o d hh hsmall price δ (neg y) j =
      U s e (Patch.stream h₀ hk₀ z o d hh hsmall price δ y j) := by
  rw [Patch.stream,Arm.Rod.stream]
  refine readings_sign s e _ y (fun i => ?_) j
  rw [Arm.Rod.input,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    apply_neg,Patch.scan]
  refine matrix_sign s e hF hr h₀ hk₀ _ z (o.atLevel d hh i) ?_ δ _
  intro g hg
  change _ * o.read g = o.read g
  rw [ho]
  exact value s e hF hc hr hk hD h₀.fit g z.pole (legal h₀.fit z hg
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.below i) (by norm_num)) M.radius_pos.le)
        (zero_le_one.trans M.guard_pos)).trans hh))

theorem scan {l m : ℕ} (h : Patch.Link M K τ t n l m) (x : Atlas.Cell (n*l))
    (o : Patch.Station M Atlas.Cell.center x H) (δ : ℝ)
    (ho : ∀ g, o.read g = g.value (Anchor.cell x).pole b L D F) (y : N Graph) (j : ℤ) :
    h.scan x o δ (neg y) j = U s e (h.scan x o δ y j) :=
  stream_sign s e hF hc hr hk hD h.ready h.size (Anchor.cell x) o
    (h.scale.rod h.geometry h.steps h.pos) (h.scale.guard h.steps h.pos)
    (h.scale.small h.steps h.pos) h.price δ ho y j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end

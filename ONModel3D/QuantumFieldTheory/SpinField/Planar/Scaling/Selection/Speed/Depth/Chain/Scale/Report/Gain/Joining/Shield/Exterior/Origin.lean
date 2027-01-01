module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Shift

/-! Embed an inner measurement into the larger physical record using an empty exterior. The original graph and its width price agree before applying the generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)
variable {V : Type} [MeasurableSpace V] {C : ℝ} {Y : Finset Site}
    (L : Record F V η θ C Y)
    (φ : W → V) (hφ : Measurable φ) (hG : ∀ w, L.graph (φ w) = D.graph w)

theorem natural (h : D.closed) : D.Natural :=
  fun a b ha => h a b ha.le

def origin (hG : ∀ w, L.graph (φ w) = D.graph w) : space L →ₗ[ℝ] space D where
  toFun x := ⟨fun a => N.pre φ hφ (x.val a),by
    intro a b hab w
    rw [N.pre_apply,N.pre_apply,← hG w]
    exact x.property a b hab (φ w)⟩
  map_add' x y := by
    refine Subtype.ext (funext fun a => ?_)
    exact map_add (N.pre φ hφ) (x.val a) (y.val a)
  map_smul' c x := by
    refine Subtype.ext (funext fun a => ?_)
    exact map_smul (N.pre φ hφ) c (x.val a)

theorem origin_pre (x : space L) (a : Band η θ) :
    valueAt D a (origin D L φ hφ hG x) = N.pre φ hφ (valueAt L a x) := rfl

theorem origin_at (x : space L) (a : Band η θ) (w : W) :
    valueAt D a (origin D L φ hφ hG x) w = valueAt L a x (φ w) :=
  N.pre_apply φ hφ (valueAt L a x) w

theorem origin_initial (hD : D.Natural) (hL : L.Natural) (f : Table.Map V) :
    origin D L φ hφ hG (coefficients L hL f 0) =
      coefficients D hD (N.pre φ hφ f) 0 := by
  refine ext D fun a w => ?_
  rw [origin_at,coefficients_zero,coefficients_zero]
  simp only [seed,Table.ofBound_apply,N.pre_apply,hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end

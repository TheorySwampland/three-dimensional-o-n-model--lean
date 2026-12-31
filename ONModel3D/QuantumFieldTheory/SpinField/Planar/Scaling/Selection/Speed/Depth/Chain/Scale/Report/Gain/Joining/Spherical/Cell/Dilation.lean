module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Cell

/-! The reflected form at every positive scale is the squared norm of an actual magnetic dilation, with no extra constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match

open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Stress.Insertion.Radial (Band flow)

variable {G : Reference.Source} {X Y : Sphere.Row}
    (s : Data Q K Δ) (hg : Reference.Generates G Q) {t : Spacing} {p : ℝ}

theorem shrink (hx : X.inside) (h : X.square Q) (ht : t.val ≤ 1) :
    read s hg (hx.shrink Δ ht) (h.move s.covariance hx.good.compact t 0) =
      flow (magneticExtension K) Δ t.val (read s hg hx h) := by
  have hm : (X.shrink Δ t).square Q := h.move s.covariance hx.good.compact t 0
  let P : Inner Q 0 t := ⟨_,inside hg hx t hm⟩
  have hp : inward s 0 t P = read s hg hx h := by
    apply equal_of_reads s.conformal
    intro w
    rw [read_word]
    exact inward_word s _ hx.good.compact P (record_ae hm) _
  rw [← hp]
  exact nested s 0 (R := Sphere.unit) (t := t) (one_mul _).symm ht P

theorem form (hx : X.inside) (h : X.square Q) (ht : t.val ≤ 1) :
    Sphere.form Q Δ t X X = ‖flow (magneticExtension K) Δ t.val (read s hg hx h)‖^2 := by
  rw [← shrink s hg hx h ht]
  exact reflected_norm s hg (hx.shrink Δ ht) (h.move s.covariance hx.good.compact t 0)

theorem contraction (hx : X.inside) (h : X.square Q) (hp : 0 ≤ p)
    (hv : read s hg hx h ∈ (Band (magneticExtension K) Δ p)ᗮ)
    (ht : t.val ≤ 1) :
    Sphere.form Q Δ t X X ≤ t.val^(2*p) * Sphere.Row.pair Q X X := by
  rw [form s hg hx h ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) (Multiple.Expansion.orthogonal_decay
    s.conformal s.bounded hp ⟨t.property,ht⟩ hv) 2).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast t.property.le,Nat.cast_ofNat,mul_comm p]
  exact mul_le_mul_of_nonneg_left (read_norm s hg hx h) (Real.rpow_nonneg t.property.le _)

def anchored (hx : X.localCell) (h : X.square Q) : Hall K Δ :=
  read s hg (hx.inside Δ) (h.anchor s.covariance hx.1)

theorem anchored_norm (hx : X.localCell) (h : X.square Q) :
    ‖anchored s hg hx h‖^2 ≤ Sphere.Row.pair Q X X :=
  (read_norm s hg (hx.inside Δ) (h.anchor s.covariance hx.1)).trans_eq
    (Sphere.Row.pair_anchor s.covariance hx.1 hx.1)

theorem anchored_decay (hx : X.localCell) (h : X.square Q) (hp : 0 ≤ p)
    (hv : anchored s hg hx h ∈ (Band (magneticExtension K) Δ p)ᗮ)
    (ht : t.val ≤ 1) :
    Sphere.form Q Δ t (X.anchor Δ) (X.anchor Δ) ≤ t.val^(2*p) * Sphere.Row.pair Q X X := by
  refine (contraction s hg (hx.inside Δ) (h.anchor s.covariance hx.1) hp hv ht).trans_eq ?_
  rw [Sphere.Row.pair_anchor s.covariance hx.1 hx.1]

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Pack
import Mathlib.Tactic.Linarith

/-! Combine physical magnetic legs and normalized overflow tests in a single forest, using the same restriction on their spots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open Precision.Forest (value)
open Shield.Raw.Gate (discount)
open Reference Recovery.Letter
open Real (exp)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H : Field 2 → ℝ}
    {x : Point 2} {r : Spacing} {L M : ℝ}

open Precision.Circuit.Prune

variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {δ t K s η a b d : ℝ} {ht : 100 ≤ s} {R : Spot → Prop}

theorem gap_support (hs : 100 ≤ s) (x : Point 2) (r : Spacing) :
    band x r.val ⊆ Volume.center ⁻¹' (gapRing x r).shell s := by
  intro z hz
  have hl : r.val/2 < radius (z-x) := hz.1
  have hu : radius (z-x) < r.val := hz.2
  have he := Nest.Ring.extent_large (a := gapRing x r) (by linarith only [hs] : 1 ≤ s)
  change 10^6 * (10*r.val) ≤ _ at he
  change 10*r.val / 10^7 ≤ dist (Volume.center z) (Volume.center x) ∧
    dist (Volume.center z) (Volume.center x) ≤ (gapRing x r).extent s
  rw [Volume.dist_center]
  constructor <;> linarith! only [hl,hu,(r.property : 0 < r.val),he]

theorem Guard.guardTest (h : Guard R μ ht η a U X) : GuardTest μ U X := by
  obtain ⟨x,r,Z,_,hu,hm,hz,_,ha,rfl⟩ := h
  have hloc := hm.mono (info_mono ((gap_support ht x r).trans (Set.preimage_mono hu))) le_rfl
  refine ⟨⟨(hloc.div_const a).mono (info_le _) le_rfl,1/a,?_⟩,
    .of_forall fun ω => div_nonneg (hz ω).1 ha.le,hloc.div_const a⟩
  exact .of_forall fun ω => (abs_of_nonneg (div_nonneg (hz ω).1 ha.le)).trans_le
    (div_le_div_of_nonneg_right (hz ω).2 ha.le)

def guardedLayout (R : Spot → Prop) (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ t K : ℝ) (ht : 100 ≤ s) (η a : ℝ) : Precision.Forest.Layout Volume.Space (Field 2) where
  test := GuardTest μ
  leg := Leg R μ V δ t K
  gap := Guard R μ ht η a
  unit := GuardTest.unit μ
  enlarge h g := g.enlarge h
  join _ h g := h.mul g
  ordinary h := h.guardTest
  retained h := h.guardTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

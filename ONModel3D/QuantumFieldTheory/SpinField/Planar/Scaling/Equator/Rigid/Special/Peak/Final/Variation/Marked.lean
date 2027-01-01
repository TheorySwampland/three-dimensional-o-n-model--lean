module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Read
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancel the interior part of the field against the masked bulk before pricing
the joint observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

open Source.Insertion (cov mean_sub mean_smul)

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem marked_eq (hr : Arm F P r X) (i : Fin 3) (t : ℝ) :
    let y := affine f g t
    let v := affine ω b t
    let u := Ward.variation F (Ward.special i) y v
    Ward.marked F r i y v =
      (F.mean y (slot F r 0 y * F.field (F.blank r 0 u)) -
       localFee F r 0 f g ω b t * F.mean y (F.point 0 * F.field u)) -
       F.one r 0 y v * Ward.scalar F (Ward.special i) y v := by
  intro y v u
  have hc : CompactSource y := Source.Expansion.compact h.segment.base h.segment.direction t
  have hu : CompactSource u := h.compact_variation (special h.room i) t
  have hm := hu.removed F r 0
  obtain ⟨K,_,hy⟩ := hr.slot 0
  have hy' := hy.bounded h.segment.smooth hc
  have hp := Source.Insertion.point_bounded (F := F) h.segment.smooth 0
  have h₁ := Frame.covered_field (F := F) h.segment.smooth hu
  have h₂ := Frame.covered_field (F := F) h.segment.smooth hm
  have hw : IsBoundedObservable (F.weight y) := h.weight t
  have he : Source.Insertion.bulk F r 0 y = slot F r 0 y := by
    rw [Frame.bulk_weight]
    rfl
  have hd : F.insert r 0 y v = slot F r 0 y - localFee F r 0 f g ω b t • F.point 0 := by
    rw [Frame.insert_mask,Frame.position_zero,localFee,Frame.position_zero]
    rfl
  change F.mean y (-(Source.Insertion.bulk F r 0 y * F.field (F.removed r 0 u))) +
    cov F y (F.insert r 0 y v) (F.field u) = _
  rw [he,cov,← show F.one r 0 y v = F.mean y (F.insert r 0 y v) from rfl,hd,
    sub_mul,smul_mul_assoc,mean_sub (X := slot F r 0 y * F.field u)
      (Y := localFee F r 0 f g ω b t • (F.point 0 * F.field u)) hw (hy'.mul h₁) ((hp.mul h₁).smul _),mean_smul,
    Frame.blank,Frame.field_sub h.segment.smooth hu.integrable hm.integrable,mul_sub,
    mean_sub (X := slot F r 0 y * F.field u)
      (Y := slot F r 0 y * F.field (F.removed r 0 u)) hw (hy'.mul h₁) (hy'.mul h₂),← neg_one_smul ℝ _,mean_smul]
  unfold Ward.scalar
  dsimp only [u]
  ring

theorem markedJet (hr : Arm F P r X) (i : Fin 3) :
    Jet (n+1) (X^89) (fun t => Ward.marked F r i
      (affine f g (t/2/2/2)) (affine ω b (t/2/2/2)) * ratio F M f g (t/2/2/2)^2) := by
  have hv := special h.room i
  have hu := (h.holeJet hr hv).narrow.narrow
  have hw := Jet.multiply h.large (h.coefficientJet hr 0) (h.sensorJet hr.ready hv).narrow
  have hx := Jet.minus h.large hu hw
  have hm : Jet (n+1) (X^1) (ratio F M f g) :=
    (Power.const h.large (by norm_num) (by norm_num)).jet (Jet.of_series h.measure)
  have h₁ := Jet.multiply h.large hx hm.narrow.narrow
  have h₂ := Jet.multiply h.large (h.one hr 0) (h.fieldJet hr.ready hv).narrow.narrow
  refine (Jet.minus h.large h₁ h₂).congr fun t _ => ?_
  rw [h.marked_eq hr]
  ring

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

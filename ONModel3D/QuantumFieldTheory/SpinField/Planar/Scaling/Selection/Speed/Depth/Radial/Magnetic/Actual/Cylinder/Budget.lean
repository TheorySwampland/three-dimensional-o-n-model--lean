module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential canonical layer costs control every regular moment
seminorm, with a constant independent of the time offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum layer_size)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open Critical
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

open Chain.Scale.Report.Gain.Carrier
open Letter.Packet (Localized)
open Real (exp)

theorem budget (hd : 0 < d) (a : ℕ) :
    ∃ B > (0:ℝ), ∀ {k : ℕ} {C : ℝ} {x : Hilbert v.q}, 2 ≤ k →
      Decays v.q k d C (canon (model_positive v) x) → Moment.size v.fixed a k x ≤ B*C := by
  obtain ⟨b,hb,hw⟩ := Contact.weighted hd (a+1)
  refine ⟨2*(b+1),by positivity,?_⟩
  intro k C x hk hf
  let f (r : ℕ) := inject v.fixed r (canon (model_positive v) x r)
  have hl (r : ℕ) : Localized (r+1) (f r) :=
    (source v.fixed).localize_expand (S := box r) (T := cubes.box (r+1)) subset_rfl _
  let B := 2*(b+1)
  have hB : 0 < B := by unfold B; positivity
  have hr (r : ℕ) : Moment.size v.fixed a k (f r).val ≤
      B * (exp (d*r) * layer_size v.q k (canon (model_positive v) x) r) := by
    refine ((hl r).size_le a hk).trans ?_
    rw [← mul_assoc,← mul_assoc B]
    refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
    have he : Meet.Reading.Orbit.weight (a+1) (r+1) = ((r:ℝ)+2)^(a+1) := by
      unfold Meet.Reading.Orbit.weight
      push_cast
      ring
    unfold B
    rw [he,mul_assoc 2 (b+1)]
    exact mul_le_mul_of_nonneg_left ((hw r).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)) zero_le_two
  have hs := canon_hasSum (model_positive v) x hd hk hf
  have ht : Summable fun r => Moment.size v.fixed a k (f r).val :=
    Summable.of_nonneg_of_le (fun _ => Moment.size_nonneg ..) hr (hf.summable.mul_left B)
  have he : (∑' r, (f r).val) = x := hs.tsum_eq
  refine le_trans ?_ ((ht.tsum_le_tsum hr (hf.summable.mul_left B)).trans ?_)
  · rw [← he]
    exact Letter.Center.Test.sum_le (f := f) hk hs.summable ht
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.bound hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end

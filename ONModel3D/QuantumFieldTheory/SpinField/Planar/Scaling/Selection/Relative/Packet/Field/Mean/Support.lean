module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! The hidden-letter average has bounded pointwise size and only
uses the records in the union of the translated observation cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] {W : Reader A} {n : ℕ} {a : ℝ}

open Critical Critical.Interaction QFTInfra.Foundation
open Recovery.Smooth.Exterior
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Planar.Recovery.Strong.Magnetic (info)

theorem mean_measurable (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    Measurable (mean W n f) :=
  Finset.measurable_sum _ fun x _ => measurable_const.mul (Image.weight_measurable W (box n) x)

theorem abs_mean_le (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ)
    (ω : Field 2) : |mean W n f ω| ≤ ∑ x, |f x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (Image.weight_bounds W _ x ω).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (Image.weight_bounds W _ x ω).2

private theorem site_measurable (hw : Inside W a) (i : Site) (b : A)
    {U : Set (Point 2)} (hu : Metric.closedBall (embed i) a ⊆ U) :
    Measurable[info U] (fun ω => (W.sensor.read ω i).mass b) := by
  suffices ht : @Measurable (Field 2) (Field 2) (info U) (information (core a))
      (fun ω => ω.comp (Reference.translate i)) from (hw b).comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info U
  refine Measurable.of_eval fun g => ?_
  have hs : tsupport ⇑(Reference.translate i g.val) ⊆ Metric.closedBall (embed i) a := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra hn
    apply hx
    change g.val (x-embed i) = 0
    exact g.property _ hn
  have hc : HasCompactSupport ⇑(Reference.translate i g.val) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs
  exact Planar.Recovery.Strong.Magnetic.evaluate hc (hs.trans hu)

theorem measurable_mean (hw : Inside W a) {U : Set (Point 2)}
    (hi : ∀ i ∈ box n, Metric.closedBall (embed i) a ⊆ U) (f : (↥(box n) → A) → ℝ) :
    Measurable[info U] (mean W n f) := by
  let _ : MeasurableSpace (Field 2) := info U
  refine Finset.measurable_sum _ fun x _ => measurable_const.mul ?_
  exact Finset.measurable_prod _ fun j _ => site_measurable hw _ (x j) (hi _ j.property)

theorem mean_ball (hw : Inside W a) (ha : a < 1/2) (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    Measurable[info {y : Point 2 | Critical.Interaction.radius y < 2*(n+1:ℝ)}] (mean W n f) := by
  refine measurable_mean hw (fun i hi y hy => ?_) f
  have ht := norm_le_norm_sub_add y (embed i)
  have hu := (Critical.mem_box_norm.mp hi)
  rw [embed_norm] at ht
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  exact (Collision.Ring.radius_le_two_norm _).trans_lt (by linarith only [ht,hu,hy,ha])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end

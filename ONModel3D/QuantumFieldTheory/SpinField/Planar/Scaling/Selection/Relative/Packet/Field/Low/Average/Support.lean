module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
public import Mathlib.Tactic.Linarith

/-! A finite table reads only the union of its translated cells. A distance margin of two keeps the full support of each window outside the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet.Reading
open Stress
open Equator.Rigid (normalizedKernel normalizedLaw)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {n : ℕ}

open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Recovery.Smooth.Exterior
open Stress.Fixed.Construction.Mesh.Root (embed)
open Planar.Recovery.Strong.Magnetic (info)


private theorem placed_outside {R : Spacing} {i : Site} (h : R.val+2 ≤ radius (embed i))
    {x : Point 2} (hx : x ∈ Metric.closedBall (embed i) v.a) : R.val < radius x := by
  have he : radius (embed i) ≤ radius (embed i - x) + radius x := by
    rw [Collision.radius_eq_length,Collision.radius_eq_length,Collision.radius_eq_length]
    exact norm_le_norm_sub_add (WithLp.toLp 2 (embed i) : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 x)
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at hx
  linarith only [he,hx,h,v.actual.narrow,Collision.Ring.radius_le_two_norm (embed i - x)]

private theorem exterior_letter {R : Spacing} {i : Site}
    (hi : R.val+2 ≤ radius (embed i)) (b : A) :
    Measurable[info {y : Point 2 | R.val < radius y}]
      (fun ω => (v.W.sensor.read ω i).mass b) := by
  let U := {y : Point 2 | R.val < radius y}
  have ht : @Measurable (Field 2) (Field 2) (info U) (information (core v.a))
      (fun ω => ω.comp (Reference.translate i)) := by
    unfold information
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace (Field 2) := info U
    refine Measurable.of_eval fun f => ?_
    have hs : tsupport ⇑(Reference.translate i f.val) ⊆ Metric.closedBall (embed i) v.a := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall,dist_eq_norm]
      by_contra hn
      apply hy
      exact f.property (y - embed i) hn
    exact Planar.Recovery.Strong.Magnetic.evaluate
      ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs)
      (hs.trans fun _ hy => placed_outside v hi hy)
  exact (v.actual.inside b).comp ht

theorem support {R : Spacing} {T : Finset Site} (hT : distant R T)
    (g : (↥T → A) → ℝ) :
    ∃ h : MemLp (value v.W T g) 2 (normalizedLaw Q).toMeasure,
      h.toLp _ ∈ Radial.exterior v.system 0 R := by
  let U := {y : Point 2 | R.val < radius y}
  have hm : Measurable[info U] (value v.W T g) := by
    let _ : MeasurableSpace (Field 2) := info U
    refine Finset.measurable_sum _ fun x _ => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun j _ =>
      exterior_letter v (hT.2 _ j.property) (x j)
  have hb (ω) : ‖value v.W T g ω‖ ≤ ∑ x, |g x| := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul,abs_of_nonneg (Image.weight_bounds v.W _ x ω).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (Image.weight_bounds v.W _ x ω).2
  have h : MemLp (value v.W T g) 2 (normalizedLaw Q).toMeasure :=
    .of_bound (hm.mono (Recovery.Strong.Magnetic.info_le _) le_rfl).aestronglyMeasurable
      _ (.of_forall hb)
  exact ⟨h,Annulus.outer v.system (x := 0) (r := R)
    (fun y hy => by rw [sub_zero]; exact hy) h hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end

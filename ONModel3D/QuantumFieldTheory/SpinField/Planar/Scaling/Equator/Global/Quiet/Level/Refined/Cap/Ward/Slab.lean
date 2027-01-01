module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import Mathlib.Tactic.Linarith

/-! Interpolate between the time-zero projection and the raw norm.
Reflection about the intermediate plane sends the source entirely
to negative times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future past recordSpace halfSpace)
open Planar.Recovery.Strong.Magnetic (info info_mono)
open Selection.Letter.Packet.Field.Annulus (move move_preserving move_info move_add move_zero)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_info)
open Selection.Letter.Packet.Field.Plane.Projection (pull pull_read undo)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ r : ℝ}

def above (r : ℝ) := {x : Point 2 | r < x 0}

def below (r : ℝ) := {x : Point 2 | x 0 < r}

theorem mirror_above (r : ℝ) :
    @Measurable (Field 2) (Field 2) (Planar.Recovery.Strong.Magnetic.info (below r)) (Planar.Recovery.Strong.Magnetic.info (above (-r))) zeroMirror := by
  apply zeroMirror_info
  intro x hx
  change Collision.Mirror.point 0 x 0 < r
  rw [Collision.Mirror.point_apply,ite_eq_left rfl]
  linarith only [show -r < x 0 from hx]

theorem slab (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hc : Stress.ConformalLaw Q Δ) (hr : 0 < r)
    {x y : Lp ℝ 2 Q.toMeasure}
    (hx : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (above (2*r))] x Q.toMeasure)
    (hy : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below r)] y Q.toMeasure) :
    ⟪x,y⟫^2 ≤ ‖(recordSpace Q).starProjection x‖ * ‖x‖ * ‖y‖^2 := by
  obtain ⟨_,ha,hl⟩ := id hQ
  let t : Point 2 := Pi.single 0 r
  have ht : t 0 = r := Pi.single_eq_same _ _
  let M := pull (move_preserving hc (-t))
  let N := pull (move_preserving hc t)
  let J := pull (Planar.Recovery.Plane.mirror_preserving hν hS hl)
  let P := (recordSpace Q).starProjection
  have hu : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (above r)] (M x) Q.toMeasure := by
    refine pull_read _ (move_info (-t) ?_) hx
    intro z hz
    change 2*r < z 0 - -(t 0) at hz
    change r < z 0
    linarith only [ht,hz]
  have h₁ : M x ∈ halfSpace Q future := mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hu.mono (info_mono fun _ h => hr.trans h))
  have h₂ : M y ∈ halfSpace Q past := by
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr (pull_read _ (move_info (-t) ?_) hy)
    intro z hz
    change z 0 - -(t 0) < r at hz
    change z 0 < 0
    linarith only [ht,hz]
  have h₃ : x ∈ halfSpace Q future := mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hx.mono (info_mono fun _ h => (mul_pos two_pos hr).trans h))
  have hj : AEStronglyMeasurable[Planar.Recovery.Strong.Magnetic.info (below (-r))] (J (M x)) Q.toMeasure := by
    have he := mirror_above (-r)
    rw [neg_neg] at he
    exact pull_read _ he hu
  have h₄ : N (J (M x)) ∈ halfSpace Q past := by
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr (pull_read _ (move_info t ?_) hj)
    intro z hz
    change z 0 - t 0 < -r at hz
    change z 0 < 0
    linarith only [ht,hz]
  have he : N (M x) = x :=
    undo _ _ (fun ω => by rw [move_add,neg_add_cancel,move_zero]) _
  have hsep := Planar.Recovery.Plane.separation hν hS ha hl hn
  have hp : ‖P (M x)‖^2 ≤ ‖P x‖ * ‖x‖ := by
    have hh : ⟪J (M x),M x⟫ = ⟪P (M x),P (M x)⟫ :=
      Planar.Recovery.Plane.reflected hν hS ha hl hn h₁ h₁
    rw [← real_inner_self_eq_norm_sq,← hh,real_inner_comm,← N.inner_map_map,he,
      hsep _ h₃ _ h₄]
    refine ((real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      ((recordSpace Q).norm_starProjection_apply_le _) (norm_nonneg _))).trans_eq ?_
    rw [N.norm_map,J.norm_map,M.norm_map]
  rw [← M.inner_map_map x y,hsep _ h₁ _ h₂]
  have hu' : ‖P (M y)‖ ≤ ‖y‖ :=
    ((recordSpace Q).norm_starProjection_apply_le _).trans_eq (M.norm_map _)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (sq_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end

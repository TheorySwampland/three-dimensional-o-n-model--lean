module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Line
import Mathlib.Tactic.FinCases

/-! The source is real and the mirror of the radius-two disk
fixes it. Hence reflection in the real axis is implemented on every
physical source grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space vacuum common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology
open UniqueCFT.Entropy.Pulse (planeNet)
open Selection.Speed (spacing)
open Selection.Letter.Packet.Field.Annulus (move move_zero)
open Planar.Recovery.Plane.Footprint (planeLift)
open Planar.Recovery.Plane (future past halfSpace recordSpace)
open Thermal.Dose.Transport.Physical (disc_disk)

variable {Q : FieldLaw 2} {Δ : ℝ} (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)

theorem no_shift (x : space Q) : (shiftKeeps hc 0).act x = x := by
  have he : planeLift 0 = 0 := by
    funext i
    fin_cases i <;> simp [planeLift]
  refine Subtype.ext (Lp.ext (((shiftKeeps hc 0).lift_ae x.val).trans ?_))
  refine .of_forall fun z => congrArg x.val (show Selection.Letter.Packet.Field.Annulus.move (planeLift 0) z = z from ?_)
  rw [he,move_zero]

theorem centred {s : ℝ} (hs : 0 < s) (x : space Q) :
    Path.atRadius hd hc hm hs x = lawCircle hd hc hm 0 hs x := by
  have hh : (shiftKeeps hc 0).symm.act x = x := by
    rw [← no_shift hc ((shiftKeeps hc 0).symm.act x),Keeps.act_symm]
  rw [lawCircle_apply,no_shift hc,hh,Path.atRadius_apply]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Line G ξ) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht he
  let C := Dilation.Reality.plane hν (nested_le U hW) (ht.mono_left hu)
  have hξ (T) : C.act (J (Sphere.source hν hS hp hP hd T)) = J (Sphere.source hν hS hp hP hd T) := by
    exact (Path.j_star r hν hS ha hl hn hu (nested_le U hW) ht he _).trans
      (congrArg J (source_real hd hν hS hp hP T))
  have hg := great hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hN {A : Set ℂ} (ho : IsOpen A) : planeNet G.net A =
      Light.Plane.localNet hν (nested_le U hW) (ht.mono_left hu) A := g.plane ho
  refine line_of_disk K C (Dilation.Reality.plane_origin hν _ _) (fun A ho => ?_) ?_ hg hξ
    (fun T => ?_)
  · rw [hN ho]
    exact Dilation.Reality.plane_net _ _ _ _
  · rw [hN Metric.isOpen_ball,Corner.double_disk]
    exact disc_disk hν hS ha hl hn hu hW ht he 2
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  have hh := physical_radius r hν hS ha hl hn hu hW ht he hp hd hf K hD hY two_pos
    (Sphere.source hν hS hp hP hd T)
  change (mirror (double_standard G two_pos)).act (C.act (J (Sphere.source hν hS hp hP hd T))) =
    J (Path.atRadius hd hf (common hν hS ha hl hn) two_pos (Sphere.source hν hS hp hP hd T)) at hh
  rw [hξ,centred,source_fixed hd hf (common hν hS ha hl hn) hν hS hp hP 0 two_pos
    (by norm_num) T] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Rotation

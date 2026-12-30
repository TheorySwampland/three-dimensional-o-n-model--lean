module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
import UniqueCFT.Conformal.Modular.Table.Translation

/-! Translate a centred inversion to any circle. Time conjugation
preserves the plane algebras and commutes with translations on the
magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology
open Metric
open Corner (circle Circles)
open Rigid.Special.Axis.MagneticNet.Disk (shift_develop_image)
open Planar.Recovery.Plane (space future past halfSpace recordSpace)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Geometry.Wedge (Translation conjugate mem_conjugate)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Table (translation translate_eq)
open Thermal.Dose.Transport.Physical (mirror_transport)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {Q : FieldLaw 2} {Δ : ℝ}

theorem conjugate_product (C M : Conjugation H) (A : VonNeumannAlgebra H) :
    conjugate (C.act.trans M.act) A = M.image (C.image A) := by
  let u : Motion H := C.act.trans M.act
  have hs (x : H) : u.symm x = C.act (M.act x) := by
    rw [u.symm_apply_eq]
    change x = M.act (C.act (C.act (M.act x)))
    rw [C.twice,M.twice]
  refine VonNeumannAlgebra.ext fun X => ?_
  rw [mem_conjugate,M.mem_image,C.mem_image]
  have he : u.conjStarAlgEquiv.symm X = C.push (M.push X) := by
    refine ContinuousLinearMap.ext fun y => ?_
    change u.symm (X (u y)) = C.act (M.act (X (u y)))
    rw [hs]
  rw [he]

theorem shift_circle (ht : T.Covariant G.net.alg) (w : ℂ) (s : ℝ) :
    conjugate (translation T (plane w)) (planeNet G.net (ball 0 s)) = planeNet G.net (ball w s) := by
  rw [planeNet_open _ isOpen_ball,translate_eq ht,shift_develop_image,planeNet_open _ isOpen_ball]
  have he : (fun z : ℂ => z + w) '' ball 0 s = ball w s := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_ball_iff_norm,add_sub_cancel_right,← mem_ball_zero_iff]
    · intro hz
      exact ⟨z-w,mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hz),sub_add_cancel _ _⟩
  rw [he]

theorem reflections_of_circles (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    {j : space Q →ₗᵢ[ℂ] H} (C : Conjugation H) (hΩ : C.act G.vacuum = G.vacuum)
    (hn : ∀ A, IsOpen A → C.image (planeNet G.net A) = planeNet G.net A)
    (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hj : ∀ w x, T.op (plane w) (j x) = j ((shiftKeeps hc w).act x))
    (hj' : ∀ w x, C.act (T.op (plane w) (j x)) = T.op (plane w) (C.act (j x)))
    (he : ∀ s, planeNet G.net (ball 0 s) = double G s)
    (hr : ∀ {s : ℝ} (hs : 0 < s) x,
      (mirror (double_standard G hs)).act (C.act (j x)) = j (Path.atRadius hd hc hm hs x))
    (hi : Circles G) : Reflections hd hc hm G j := by
  intro w s hs
  obtain ⟨k,hk⟩ := hi w s hs
  let u := translation T (plane w)
  have hh : conjugate u (double G s) = planeNet G.net (ball w s) := by
    rw [← he]
    exact shift_circle ht _ _
  have hm' := mirror_transport (double_standard G hs) k (show u G.vacuum = G.vacuum from hv _) hh
  refine ⟨C.act.trans (mirror k).act,?_,fun x => ?_,fun A ho hw => ?_⟩
  · change (mirror k).act (C.act G.vacuum) = _
    rw [hΩ]
    exact modularConjugation_vacuum k.1 k.2
  · let y := (shiftKeeps hc w).symm.act x
    have hx : j x = T.op (plane w) (j y) := by
      rw [hj]
      exact congrArg j ((shiftKeeps hc w).act_symm x).symm
    change (mirror k).act (C.act (j x)) = _
    rw [hx,hj']
    change (mirror k).act (u (C.act (j y))) = _
    rw [hm',hr]
    exact (hj w _).trans (congrArg j (by rw [lawCircle_apply,Path.atRadius_apply]))
  · rw [conjugate_product,hn _ ho,hk A ho hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

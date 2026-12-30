module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import Mathlib.Tactic.Ring

/-! On every disk the modular group is the product of a translation,
a translation reflected in the radius-two disk, and a translation.
The three scalar parameters vanish at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

open UniqueCFT.Geometry.Wedge
open Thermal.Dose.Transport.Physical (Triangle)
open Real (exp log)
open scoped Topology InnerProductSpace Real
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (clock scaling middle disk disk_standard disk_dilate
  inversion heats cones turn turn_apply mirror_transport Heats)
open Disk (double_standard)
open Corner (mirror_radius)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H} {b : ℝ}
    (S : Space G T V) (h : Speed G T)

include S

private theorem twice_mirror (v : ℝ) :
    turn (mirror (double_standard G two_pos)) (clock T (4*v)) =
      turn (inversion h) (clock T v) := by
  let r := 2 * log 2
  have hr : exp r = 4 := by
    rw [show r = log 2 + log 2 by unfold r; ring,Real.exp_add,Real.exp_log two_pos]
    norm_num
  have hu := (cones h S).scale r v
  rw [hr] at hu
  have hf (y : H) : (inversion h).act (scaling h r y) =
      scaling h (-r) ((inversion h).act y) := by
    have hh := (heats h S).flip r ((inversion h).act y)
    rwa [(inversion h).twice] at hh
  have he (x : H) : clock T (4*v) (scaling h r x) = scaling h r (clock T v x) :=
    DFunLike.congr_fun hu.symm x
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [turn_apply,turn_apply,mirror_radius S h two_pos,mirror_radius S h two_pos]
  change scaling h r ((inversion h).act (clock T (4*v) (scaling h r ((inversion h).act x)))) = _
  rw [he,hf,Heats.dilate_add,add_neg_cancel,(scaling h).zero]
  rfl

theorem factor (hb : 0 < b) (t : ℝ) :
    unitary (standard (disk_standard h hb).1 (disk_standard h hb).2) t =
      clock T (b*step t) * turn (mirror (double_standard G two_pos))
        (clock T (4*(bend t/b))) * clock T (b*step t) := by
  have hc := cones h S
  obtain ⟨k,s,ht,hr,-⟩ := hc.triangle
  let c := clock T (-1) * scaling h (log 2)
  have hv : c G.vacuum = G.vacuum := by
    change clock T (-1) (scaling h (log 2) G.vacuum) = _
    rw [show scaling h (log 2) G.vacuum = G.vacuum from unitary_vacuum _ _ _]
    exact S.fixed _
  have he : conjugate c (G.net.alg middle) = disk G 1 :=
    Thermal.Dose.Transport.Physical.middle_disk h S
  have hj := mirror_transport hc.middle (disk_standard h one_pos) hv he
  have hk (v : ℝ) : turn (inversion h) (clock T v) = k v := by
    refine Eq.trans ?_ (ht.symmetric_translation hr v)
    change turn (inversion h) (clock T v) = c * turn (mirror hc.middle) (c⁻¹ * clock T v * c) * c⁻¹
    refine LinearIsometryEquiv.ext fun x => ?_
    obtain ⟨y,rfl⟩ := c.surjective x
    change (mirror (disk_standard h one_pos)).act
      (clock T v ((mirror (disk_standard h one_pos)).act (c y))) =
      c ((mirror hc.middle).act (c.symm (clock T v (c ((mirror hc.middle).act (c.symm (c y)))))))
    rw [c.symm_apply_apply,← hj,← hj,c.apply_symm_apply]
  have hl : conjugate (scaling h (log b)) (disk G 1) = disk G b := by
    rw [disk_dilate h S,mul_one,Real.exp_log hb]
  have hh := unitary_covariant (disk_standard h one_pos).1 (disk_standard h one_pos).2
    hl (show scaling h (log b) G.vacuum = G.vacuum from unitary_vacuum _ _ _)
    (disk_standard h hb).1 (disk_standard h hb).2 t
  have h₁ := unitary_covariant hc.middle.1 hc.middle.2 he hv
    (disk_standard h one_pos).1 (disk_standard h one_pos).2 t
  rw [hh,h₁,twice_mirror S h,hk]
  exact (congrArg (fun g => scaling h (log b) * g * (scaling h (log b))⁻¹)
    (centred ht t)).trans (dilated ht t hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

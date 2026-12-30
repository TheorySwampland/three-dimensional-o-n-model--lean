module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Factor
import UniqueCFT.Conformal.Modular.Tomita
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reflection in the radius-two disk exchanges concentric disk
algebras with commutants at complementary radii. -/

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
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

theorem image_product (J K : Conjugation H) (U : Motion H)
    (he : ∀ y, J.act y = U (K.act y)) (M : VonNeumannAlgebra H) :
    J.image M = conjugate U (K.image M) := by
  have hf (y : H) : J.act y = K.act (U.symm y) := by
    apply J.act.injective
    rw [J.twice,he,K.twice,U.apply_symm_apply]
  refine VonNeumannAlgebra.ext fun X => ?_
  have hp : J.push X = K.push (U.conjStarAlgEquiv.symm X) := by
    refine ContinuousLinearMap.ext fun y => ?_
    change J.act (X (J.act y)) = K.act (U.symm (X (U (K.act y))))
    rw [hf,he]
  rw [J.mem_image,mem_conjugate,K.mem_image,hp]

include S h

theorem opposite (hb : 0 < b) :
    (mirror (double_standard G two_pos)).image (disk G b) = (disk G (4/b)).commutant := by
  let r := 2 * log 2 - 2 * log b
  have he (y : H) : (mirror (double_standard G two_pos)).act y =
      scaling h r ((mirror (double_standard G hb)).act y) := by
    rw [mirror_radius S h two_pos,mirror_radius S h hb,Heats.dilate_add]
    simp only [r,sub_add_cancel]
  have hr : exp r * b = 4 / b := by
    rw [show r = (log 2 + log 2) - (log b + log b) by unfold r; ring,Real.exp_sub,
      Real.exp_add,Real.exp_add,Real.exp_log two_pos,Real.exp_log hb]
    field_simp
    ring
  have hc : (mirror (double_standard G hb)).image (disk G b) = (disk G b).commutant := by
    rw [← Corner.double_disk]
    exact conjugation_image (double_standard G hb).1 (double_standard G hb).2
  rw [image_product _ _ _ he,hc,← conjugate_commutant,disk_dilate h S,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

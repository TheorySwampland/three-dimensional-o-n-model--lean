module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Power
import UniqueCFT.Conformal.Diamond.ConeEnergy
import Mathlib.Tactic.Ring

/-! For a vector fixed by the mirror of the radius-two disk, the
expectation of the modular generator on a disk of arbitrary radius
is a multiple of its time-translation energy. -/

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
open UniqueCFT.Diamond.Domain
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Rigid.Special.Axis.Dilation (along unit power)
open scoped ComplexConjugate

variable {x : H}

theorem mean (J : Conjugation H) (hx : x ∈ (along T unit).generatorDomain)
    (hj : J.act x = x) (b : ℝ) :
    ⟪x,speed b J (velocity (along T unit) x)⟫_ℂ =
      Complex.I * (((b-4/b)/2 * power T unit x : ℝ) : ℂ) := by
  let U := along T unit
  have hp : ⟪x,energy U x⟫_ℂ = (power T unit x : ℂ) := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    exact energy_real U hx
  have he (a : ℝ) : ⟪x,a • velocity U x⟫_ℂ = a * (Complex.I * (power T unit x : ℂ)) := by
    change ⟪x,(a:ℂ) • (Complex.I • energy U x)⟫_ℂ = _
    rw [inner_smul_right,inner_smul_right,hp]
  have hm (y : H) : ⟪x,J.act y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
    rw [inner_conj_symm,← J.inner_eq x y,hj]
  change ⟪x,speed b J (velocity U x)⟫_ℂ = _
  rw [speed,inner_add_right,inner_add_right,hm,he,he,map_mul,map_mul,Complex.conj_I]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

include S

theorem disk_deriv (hx : x ∈ (along T unit).generatorDomain)
    (hj : (mirror (double_standard G two_pos)).act x = x) (hb : 0 < b) :
    ∃ D, HasDerivAt (fun t => motion (standard (disk_standard h hb).1 (disk_standard h hb).2) t x) D 0 ∧
      ⟪x,D⟫_ℂ = Complex.I * (((b-4/b)/2 * power T unit x : ℝ) : ℂ) := by
  refine ⟨_,?_,mean _ hx hj b⟩
  have he (t : ℝ) : motion (standard (disk_standard h hb).1 (disk_standard h hb).2) t x =
      (clock T (b*step t) * turn (mirror (double_standard G two_pos))
        (clock T (4*(bend t/b))) * clock T (b*step t)) x :=
    DFunLike.congr_fun (factor S h hb t) x
  simp_rw [he]
  exact product _ hx hj b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Arc

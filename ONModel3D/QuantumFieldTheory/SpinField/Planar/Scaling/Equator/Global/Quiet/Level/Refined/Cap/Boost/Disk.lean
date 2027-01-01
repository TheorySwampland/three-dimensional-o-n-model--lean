module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Interval
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid
public import UniqueCFT.Conformal.Modular.Covariance

/-! Transport the modular group and the conjugation of the interval
between zero and one into the physical unit disk. The opposite clock
in the factorization is the disk conjugate of the original clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Modular (unitary standard unitary_covariant unitary_vacuum)
open UniqueCFT.Modular.Inclusion (mirror)
open Thermal.Dose.Transport.Physical (middle_disk cones disk_standard mirror_transport)

variable (S : Space G T V) (h : Speed G T)

include S

theorem disk_word {b : ℝ} (hb : |b| < 1) :
    unitary (standard (disk_standard h one_pos).1 (disk_standard h one_pos).2)
      (log ((1+b)/(1-b))) =
        clock T b * scaling h (log (1-b^2)) * turn (inversion h) (clock T b) := by
  let C := clock T (-1) * scaling h (log 2)
  have hm := middle_disk h S
  have hc := cones h S
  have hv : C G.vacuum = G.vacuum := by
    change clock T (-1) (scaling h (log 2) G.vacuum) = _
    rw [show scaling h (log 2) G.vacuum = G.vacuum from unitary_vacuum _ _ _]
    exact S.fixed _
  let d := disk_standard h one_pos
  let J := inversion h
  let L := mirror hc.middle
  have hi (x : H) : J.act (C x) = C (L.act x) :=
    mirror_transport hc.middle d hv hm x
  have he (g : Motion H) :
      turn J g = C * turn L (C⁻¹ * g * C) * C⁻¹ := by
    refine LinearIsometryEquiv.ext fun x => ?_
    obtain ⟨y,rfl⟩ := C.surjective x
    change J.act (g (J.act (C y))) = C (L.act (C.symm (g (C (L.act (C.symm (C y)))))))
    rw [C.symm_apply_apply,← hi,← hi,C.apply_symm_apply]
  obtain ⟨k,s,ht,hr,_⟩ := hc.triangle
  have hk : turn J (clock T b) = k b := (he _).trans (ht.symmetric_translation hr b)
  refine (unitary_covariant hc.middle.1 hc.middle.2 hm hv d.1 d.2 _).trans ?_
  rw [show turn (inversion h) (clock T b) = k b from hk]
  exact interval ht hb

theorem opposite_slide (v t : ℝ) :
    turn (inversion h) (clock T v) * scaling h t =
      scaling h t * turn (inversion h) (clock T (exp t*v)) := by
  have hf (x : ℝ) : turn (inversion h) (scaling h x) = scaling h (-x) :=
    LinearIsometryEquiv.ext ((Thermal.Dose.Transport.Physical.heats h S).flip x)
  have he := congrArg (turn (inversion h)) ((cones h S).scale t v)
  rw [map_mul,map_mul,hf,(scaling h).neg,inv_mul_eq_iff_eq_mul,
    ← mul_assoc,eq_mul_inv_iff_mul_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end

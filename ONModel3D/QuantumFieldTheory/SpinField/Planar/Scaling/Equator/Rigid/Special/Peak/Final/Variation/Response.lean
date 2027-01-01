module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Families
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At zero, replacing only the source by its affine tangent preserves the
first derivatives of both Ward residuals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Filter Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile (gain codim)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport
open Source.Expansion (affine)
open Source.Insertion (Curve Tangent driveTest drive)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {F : Frame} {a : Velocity} {ω b W f g : Point 2 → ℝ}
    {u v p q : ℝ → Point 2 → ℝ}

variable {Y Z U V : ℝ → Observable}
    {r s L d : ℝ} {z : Site} {i : Fin 3}

open Source.Insertion (removed_curve coefficient)
open Source.Lattice (Window)

namespace Parallel

variable (h : Parallel u v p q) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (ho : Continuous ω) (hb : Continuous b)
include h hν hρ ho hb

theorem field (a : Velocity) :
    Match (fun t => F.field (Ward.variation F a (u t) (affine ω b t)))
      (fun t => F.field (Ward.variation F a (p t) (affine ω b t))) :=
  Match.field hρ (h.left.ward hν ho hb a) (h.right.ward hν ho hb a)
    (by simp only [h.value]) (by simp only [h.value,h.slope])

theorem removed (a : Velocity) (r : ℝ) :
    Match (fun t => F.field (F.removed r 0 (Ward.variation F a (u t) (affine ω b t))))
      (fun t => F.field (F.removed r 0 (Ward.variation F a (p t) (affine ω b t)))) :=
  Match.field hρ (removed_curve F (h.left.ward hν ho hb a) r 0)
    (removed_curve F (h.right.ward hν ho hb a) r 0)
    (by simp only [h.value]) (by simp only [h.value,h.slope])

include hA

theorem marked (r : ℝ) (i : Fin 3) :
    Contact (fun t => Ward.marked F r i (u t) (affine ω b t))
      (fun t => Ward.marked F r i (p t) (affine ω b t)) := by
  have hf := h.field hν hρ ho hb (Ward.special i)
  have hi := h.insert hν hρ hA r 0 ω b
  have hu := (h.mask hρ hA r 0).mul (h.removed hν hρ ho hb (Ward.special i) r)
  exact (h.mean hρ hu.neg).add ((h.mean hρ (hi.mul hf)).sub
    ((h.mean hρ hi).mul (h.mean hρ hf)))

theorem plain (w : Window) (o : Point 2) :
    Contact (fun t => unmarked F w o (u t) (affine ω b t))
      (fun t => unmarked F w o (p t) (affine ω b t)) := by
  refine (h.mean hρ (h.field hν hρ ho hb (Ward.dilation o))).sub ?_
  unfold Ward.total
  exact Contact.sum (f := fun z t => F.clip w.L z * F.one w.u z (u t) (affine ω b t))
    (g := fun z t => F.clip w.L z * F.one w.u z (p t) (affine ω b t))
    (fun z _ => (h.one hν hρ hA w.u z ω b).scale _)

theorem center (w : Window) (i : Fin 3) :
    Contact (fun t => central F w i (u t) (affine ω b t))
      (fun t => central F w i (p t) (affine ω b t)) := by
  refine (h.marked hν hρ hA ho hb w.u i).sub ?_
  exact (Contact.sum (T := box (F.extent w.L))
    (f := fun z t => coefficient F w.a w.L i z * F.pair w.u w.v z (u t) (affine ω b t))
    (g := fun z t => coefficient F w.a w.L i z * F.pair w.u w.v z (p t) (affine ω b t))
    (fun z _ => (h.pair hν hρ hA w.u w.v z ω b).scale _)).scale _

end Parallel

theorem parallel (hν : IsFreeBoundaryState betaChi F.ν) (hW : ContDiff ℝ 1 W)
    (hK : HasCompactSupport W) (ho : ContDiff ℝ 1 ω) (hb : ContDiff ℝ 1 b) :
    let y := F.source W ω
    let g := driveTest F y ω b
    Parallel (fun t => F.source W (affine ω b t))
      (fun t => driveTest F (F.source W (affine ω b t)) (affine ω b t) b)
      (affine y g) (fun _ => g) := by
  intro y g
  have hf : ContDiff ℝ 1 y := smooth_source hν hW ho
  have hc : HasCompactSupport y := hK.mul_right
  have hg : HasCompactSupport g := hc.mul_left.mul_right
  exact ⟨sourcePath hν hW hK ho hb,affinePath hf hc (smooth_drive hν hf ho hb) hg,
    by simp [affine,y],by simp [affine,g,y]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

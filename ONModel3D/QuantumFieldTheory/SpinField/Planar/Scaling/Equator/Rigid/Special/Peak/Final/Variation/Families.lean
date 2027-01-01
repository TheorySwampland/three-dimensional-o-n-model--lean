module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contact of marked observables holds under arbitrary changes of higher order
in the source. Keep the varying count on both paths. -/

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

open Source.Insertion (bulk bulk_tangent correction_at continuous_drift point_bounded)

def charge (F : Frame) (r : ℝ) (z : Site) (ω b : Point 2 → ℝ)
    (u v : ℝ → Point 2 → ℝ) (t : ℝ) :=
  let x := F.position z
  Source.Insertion.drift F.ν (F.t + affine ω b t x) * b x * u t x +
    F.correction r z (affine ω b t) * v t x

theorem charge_tangent (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (h : Curve u v) (r : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    Tangent (fun t => (F.correction r z (affine ω b t) * u t (F.position z)) •
      F.point (F.position z))
      (fun t => charge F r z ω b u v t • F.point (F.position z)) := by
  let x := F.position z
  have he : Continuous (fun t => F.t + affine ω b t x) :=
    continuous_const.add (continuous_const.add (continuous_id.mul continuous_const))
  have hc : Continuous (fun t => F.correction r z (affine ω b t)) :=
    continuous_iff_continuousAt.mpr fun t => (correction_at hν r z ω b t).continuousAt
  refine Tangent.scaled (point_bounded hρ x)
    (fun t => (correction_at hν r z ω b t).mul (h.has t x)) ?_
  exact ((((continuous_drift hν).comp he).mul continuous_const).mul
    (h.value.comp (continuous_id.prodMk (continuous_const (y := x))))).add
      (hc.mul (h.slope.comp (continuous_id.prodMk (continuous_const (y := x)))))

structure Parallel (u v p q : ℝ → Point 2 → ℝ) : Prop where
  left : Path u v
  right : Path p q
  value : u 0 = p 0
  slope : v 0 = q 0

namespace Parallel

variable (h : Parallel u v p q)
include h

theorem mean (hρ : 0 < F.ρ) (a : Match Y Z) :
    Contact (fun t => F.mean (u t) (Y t)) (fun t => F.mean (p t) (Z t)) :=
  a.mean hρ h.left.toCurve h.right.toCurve h.value h.slope

theorem mask (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (r : ℝ) (z : Site) :
    Match (fun t => bulk F r z (u t)) (fun t => bulk F r z (p t)) :=
  ⟨_,_,bulk_tangent hρ hA h.left.toCurve r z,bulk_tangent hρ hA h.right.toCurve r z,
    by simp only [h.value],by simp only [h.value,h.slope]⟩

theorem insert (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (r : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    Match (fun t => F.insert r z (u t) (affine ω b t))
      (fun t => F.insert r z (p t) (affine ω b t)) := by
  exact (h.mask hρ hA r z).sub
    ⟨_,_,charge_tangent hν hρ h.left.toCurve r z ω b,
      charge_tangent hν hρ h.right.toCurve r z ω b,
      by simp only [h.value],by simp only [charge,h.value,h.slope]⟩

theorem one (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (r : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    Contact (fun t => F.one r z (u t) (affine ω b t))
      (fun t => F.one r z (p t) (affine ω b t)) :=
  h.mean hρ (h.insert hν hρ hA r z ω b)

theorem pair (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (r s : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    Contact (fun t => F.pair r s z (u t) (affine ω b t))
      (fun t => F.pair r s z (p t) (affine ω b t)) :=
  (h.mean hρ ((h.insert hν hρ hA r 0 ω b).mul
    (h.insert hν hρ hA s z ω b))).sub
      ((h.one hν hρ hA r 0 ω b).mul (h.one hν hρ hA s z ω b))

end Parallel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end

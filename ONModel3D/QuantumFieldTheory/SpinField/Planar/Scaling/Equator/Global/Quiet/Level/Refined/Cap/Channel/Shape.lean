module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Pair
import Mathlib.Tactic.FinCases

/-! Read either a single test or its sum with the time reflection. Both remain away from the time plane, and centering the disk commutes with this operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

def shape : Bool → RealTest → RealTest
  | false => id
  | true => Ward.pair

theorem mirror (x : Point 2) : point 0 x = (coordinateFieldMirror 0).reflect x := by
  ext i
  simp [point_apply,coordinateFieldMirror_reflect_apply]

theorem source (f : RealTest) (x : Point 2) :
    shape true f x = f x + f ((coordinateFieldMirror 0).reflect x) := rfl

theorem compact (e : Bool) (a : Test Q c) : HasCompactSupport ⇑(shape e a.f) := by
  cases e
  · exact a.support
  exact Ward.pair_compact a.support

theorem nonnegative (e : Bool) (a : Test Q c) (x : Point 2) : 0 ≤ shape e a.f x := by
  cases e
  · exact a.positive x
  exact add_nonneg (a.positive _) (a.positive _)

theorem side (e : Bool) (hx : x ∈ tsupport ⇑(shape e a.f)) :
    x ∈ tsupport ⇑a.f ∨ (coordinateFieldMirror 0).reflect x ∈ tsupport ⇑a.f := by
  cases e
  · exact Or.inl hx
  rcases tsupport_add ⇑a.f ⇑((coordinateFieldMirror 0).reflectTest a.f) hx with h|h
  · exact Or.inl h
  exact Or.inr (tsupport_comp_subset_preimage _ ((coordinateFieldMirror 0).reflect).continuous h)

theorem good (e : Bool) (a : Test Q c) : UniqueCFT.Kelvin.Good (shape e a.f) := by
  refine ⟨compact e a,fun h => ?_⟩
  have he : (0 : Point 2) ∈ tsupport ⇑a.f :=
    (side e h).elim id (by rw [map_zero]; exact id)
  exact lt_irrefl (0:ℝ) (a.upper _ he)

theorem time (e : Bool) (hx : x ∈ tsupport ⇑(shape e a.f)) : x 0 ≠ 0 := by
  cases e
  · exact (a.upper _ hx).ne'
  exact abs_pos.mp (Ward.pair_support a.upper x hx)

theorem radius_mirror (x : Point 2) : radius ((coordinateFieldMirror 0).reflect x) = radius x := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateFieldMirror_reflect_apply]
  split <;> simp

theorem plane (w : ℂ) : (coordinateFieldMirror 0).reflect (planeLift w) = planeLift w := by
  ext i
  fin_cases i <;> simp [planeLift,coordinateFieldMirror_reflect_apply]

theorem tilt_plane (e : Bool) (f : RealTest) (Δ : ℝ) (w : ℂ) (hR : 0 < R) :
    Disk.centreTest Δ w hR (shape e f) = shape e (Disk.centreTest Δ w hR f) := by
  cases e
  · rfl
  refine SchwartzMap.ext fun x => ?_
  rw [Disk.centreTest_apply,source,source,Disk.centreTest_apply,Disk.centreTest_apply,
    map_add (coordinateFieldMirror 0).reflect,map_smul (coordinateFieldMirror 0).reflect,plane,mul_add]

theorem centered (e : Bool) (a : Test Q c) (Δ : ℝ) (w : ℂ) (hR : 0 < R) :
    UniqueCFT.Kelvin.Good (Disk.centreTest Δ w hR (shape e a.f)) := by
  rw [tilt_plane]
  have h := Disk.centreTest_inside Δ w hR a.inside
  cases e
  · exact Disk.centreTest_good Δ w hR a.inside
  refine ⟨Ward.pair_compact h.1,fun hx => ?_⟩
  have he := Ward.pair_support (u := 0) (f := Disk.centreTest Δ w hR a.f)
    (fun _ hh => h.2 hh) 0 hx
  simp only [Pi.zero_apply,abs_zero,lt_self_iff_false] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end

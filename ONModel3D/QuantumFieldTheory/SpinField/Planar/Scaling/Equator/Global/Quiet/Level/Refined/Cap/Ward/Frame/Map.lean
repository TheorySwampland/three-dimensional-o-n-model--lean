module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Basic
import Mathlib.Tactic.FieldSimp

/-! An exact transfer of rays is surjective on the nonzero part of the
target density. Thus equal matrix products yield equal tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}

structure Maps (Δ : ℝ) (f g : Test Q c) (A : Coord → Coord) : Prop where
  forward : Push Δ f g A
  onto : ∀ z w, ray Δ g z w → ∃ y, ray Δ f y w ∧ A y = z

variable {A B : Coord → Coord}

theorem maps_of_inverse (h : Push Δ f g A) (h' : Push Δ g f B)
    (he : ∀ z, A (B z) = z) : Maps Δ f g A :=
  ⟨h,fun z w hz => ⟨_,h' z w hz,he z⟩⟩

theorem Maps.then_move (h : Maps Δ f g A) (h' : Maps Δ g k B) :
    Maps Δ f k (B ∘ A) := by
  refine ⟨h.forward.then_move h'.forward,?_⟩
  intro z w hz
  obtain ⟨y,hy,rfl⟩ := h'.onto z w hz
  obtain ⟨x,hx,rfl⟩ := h.onto y w hy
  exact ⟨x,hx,rfl⟩

theorem Maps.replace (h : Maps Δ f g A) (he : ∀ z, A z = B z) :
    Maps Δ f g B := (funext he) ▸ h

theorem Maps.unique (h : Maps Δ f g A) (h' : Maps Δ f k A) : g = k := by
  have hm {f g k : Test Q c} (h : Maps Δ f g A) (h' : Maps Δ f k A) : Push Δ g k id := by
    intro z w hz
    obtain ⟨y,hy,rfl⟩ := h.onto z w hz
    exact h'.forward _ _ hy
  exact equal (hm h h') (hm h' h)

theorem Maps.identity (Δ : ℝ) (f : Test Q c) : Maps Δ f f id :=
  ⟨fun _ _ h => h,fun z _ h => ⟨z,h,rfl⟩⟩

theorem scale_cancel (ha : 0 < a) (z : Coord) : scale a (scale a⁻¹ z) = z := by
  refine Coord.ext ?_ ?_ rfl
  · exact mul_inv_cancel_left₀ ha.ne' _
  change a⁻¹ * ((a⁻¹)⁻¹ * z.sq) = _
  rw [inv_inv,inv_mul_cancel_left₀ ha.ne']

theorem resize_back (d : Scalar.Law Q c Δ) (ha : 0 < a) (f : Test Q c) :
    (f.resize d.scales ha).resize d.scales (inv_pos.mpr ha) = f := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [Cayley.resize_value d,Cayley.resize_value d,smul_inv_smul₀ ha.ne',
    inv_rpow ha.le,inv_mul_cancel_left₀ (rpow_pos_of_pos ha _).ne']

theorem scaled (d : Scalar.Law Q c Δ) (ha : 0 < a) (f : Test Q c) :
    Maps Δ f (f.resize d.scales ha) (scale a) := by
  have h := resize d (inv_pos.mpr ha) (f.resize d.scales ha)
  rw [resize_back d ha f] at h
  exact maps_of_inverse (resize d ha f) h (scale_cancel ha)

theorem inverted (d : Scalar.Law Q c Δ) (f : Test Q c) :
    Maps Δ f (Cayley.radial d f) invert := by
  have h := inverse d (Cayley.radial d f)
  have he : Cayley.radial d (Cayley.radial d f) = f := by
    refine Test.ext (SchwartzMap.ext fun x => ?_)
    by_cases hu : x ∈ Planar.Recovery.Plane.future
    · have hp := Cayley.height_pos hu
      have hs : Cayley.height (Disk.turn 0 1 x) = (Cayley.height x)⁻¹ := by
        rw [Cayley.inverse,Cayley.scaled]
        field_simp
      rw [Cayley.radial_value,Cayley.radial_value,hs,inv_inv,
        Cayley.inverse (Disk.turn 0 1 x),hs,inv_inv,Cayley.inverse,smul_inv_smul₀ hp.ne',
        inv_rpow hp.le,inv_mul_cancel_left₀ (rpow_pos_of_pos hp _).ne']
    rw [Cayley.vanishes _ hu,Cayley.vanishes _ hu]
  rw [he] at h
  exact maps_of_inverse (inverse d f) h (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end

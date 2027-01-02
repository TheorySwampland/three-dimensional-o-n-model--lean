module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Translation
import Mathlib.Tactic.Linarith

/-! A sufficiently small Euclidean translation sends every fixed
compact positive source to a compact positive source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}

def Safe (f : Test Q c) (u : Point 2) := ∀ x ∈ tsupport ⇑f.f, u 0 < x 0

def shifted (f : Test Q c) (u : Point 2) : RealTest :=
  SchwartzMap.compSubConstCLM ℝ (-u) f.f

theorem shifted_support (hx : x ∈ tsupport ⇑(shifted f u)) : x+u ∈ tsupport ⇑f.f := by
  rw [← sub_neg_eq_add]
  exact tsupport_comp_subset_preimage _ (Homeomorph.subRight (-u)).continuous hx

theorem shifted_window (f : Test Q c) (u : Point 2) :
    Collision.Window (shifted f u) :=
  ⟨f.support.comp_homeomorph (Homeomorph.subRight (-u)),fun _ => f.positive _⟩

def offset (d : Scalar.Law Q c Δ) (hs : Safe f u) : Test Q c where
  f := shifted f u
  support := (shifted_window f u).1
  positive := (shifted_window f u).2
  upper x hx := by
    have h := hs _ (shifted_support hx)
    rw [Pi.add_apply] at h
    exact (lt_add_iff_pos_left _).mp h
  finite := d.mem (shifted_window f u)

theorem offset_value (d : Scalar.Law Q c Δ) (hs : Safe f u) (x : Point 2) :
    (offset d hs).f x = f.f (x+u) := by
  change f.f (x - -u) = _
  rw [sub_neg_eq_add]

theorem small_offset (f : Test Q c) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ), Safe f (t • axis i) := by
  refine IsCompact.eventually_forall_of_forall_eventually
    (P := fun t x => (t • axis (d := 2) i) 0 < x 0) f.support ?_
  intro x hx
  have h : Continuous (fun z : ℝ × Point 2 => z.1 * axis (d := 2) i 0) :=
    continuous_fst.mul continuous_const
  exact h.continuousAt.eventually_lt ((continuous_apply 0).comp continuous_snd).continuousAt
    (by simpa using f.upper x hx)

def center (d : Scalar.Law Q c Δ) (hs : Safe f u) (ha : 0 < a) :=
  (offset d hs).resize d.scales ha

theorem center_value (d : Scalar.Law Q c Δ) (hs : Safe f u) (ha : 0 < a) (x : Point 2) :
    (center d hs ha).f x = a^(3-Δ) * f.f (a • x+u) := by
  rw [center,Cayley.resize_value d,offset_value]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end

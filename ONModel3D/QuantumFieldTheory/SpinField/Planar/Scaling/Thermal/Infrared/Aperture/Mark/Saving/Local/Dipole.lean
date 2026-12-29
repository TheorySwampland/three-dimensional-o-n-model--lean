module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Space
import Mathlib.Tactic.Linarith

/-! Place a partner at a fixed axial displacement from a mark.
The whole enlarged cube remains untouched by the initial prefixes.
Translating all partners in the same direction preserves their
mutual distance and controls both cross responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local

open NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial)
open NonGaussian.Dipole.Label (Far)
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Forward (Shift)


variable {τ : Length.Band}
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

variable {N K s : ℕ} {x : Site} {L t : ℝ} {a b c d : Cell N}

/-- One axial loss estimate at every integer separation in the row. -/
def Shrink (τ : Length.Band) (K : ℕ) : Prop :=
  6 ≤ K ∧ ∀ s : ℕ, 0 < s → 24 * axial (XY.freeState τ) (K*s) ≤ axial (XY.freeState τ) (9*s)

theorem shift (hK : Shrink τ K) (hs : 0 < s)
    (hvol : Prediction.region a.val (K*s) ⊆ box N)
    (ha : t ≤ dist a.val x) (hl : L + (K*s : ℕ) ≤ t) :
    ∃ b : Cell N, Shift s a b ∧ ∀ p, Kept (ball x L) 1 p →
      axial ν s / 2 ≤ response (G N) p b a := by
  let z : Site := a.val + Pi.single 0 (s : ℤ)
  have hz : z - a.val ∈ box s := by
    rw [Critical.mem_box_norm, show z-a.val = Pi.single 0 (s:ℤ) from add_sub_cancel_left ..,
      Threshold.Step.axis_norm]
  have hm : s ≤ K*s := Nat.le_mul_of_pos_left _ (by have := hK.1; omega)
  let b : Cell N := ⟨z,hvol (region_mono _ hm (mem_region.mpr hz))⟩
  refine ⟨b,rfl,fun p hp => ?_⟩
  have clean (i : Cell N) (hi : i.val-a.val ∈ box (K*s)) : p i = 1 := by
    have h := Critical.mem_box_norm.mp hi
    rw [← dist_eq_norm,dist_comm] at h
    exact hp.2.2 i (not_lt.mpr (by linarith only [hl,ha,h,dist_triangle a.val i.val x]))
  rw [response_comm]
  have he : b.val - a.val = Pi.single 0 (s:ℤ) := add_sub_cancel_left ..
  have hc : Length.Linear.Clear p a.val (K*s) := by
    refine ⟨hp.1,hp.2.1,fun w hw => hvol (Finset.mem_image_of_mem _ hw),clean⟩
  have hz' : z-a.val ∈ box (3*s) := by
    rw [Critical.mem_box_norm] at hz ⊢
    exact hz.trans (Nat.cast_le.mpr (by omega))
  have hx := Interior.residual (in_band τ.property) hc a b
    (by change a.val-a.val ∈ box (3*s); simp [Critical.mem_box_norm]) hz' (Nat.mul_le_mul_right s hK.1)
  rw [he] at hx
  change axial ν s ≤ response (G N) p a b + 12 * axial ν (K*s) at hx
  have hl' := (hK.2 s hs).trans ((Return.Active.band τ).regular.axial_antitone
    (show s ≤ 9*s by omega))
  change 24 * axial ν (K*s) ≤ axial ν s at hl'
  linarith only [hx,hl']

theorem cross (hK : Shrink τ K) (hs : 0 < s) (h : ((K*s : ℕ):ℝ) ≤ dist a.val c.val) :
    response (G N) 1 a c ≤ axial ν s / 2 / 2 := by
  refine (Arrival.response_le (in_band τ.property).1.le le_rfl a c).trans ?_
  have ha := Return.Active.band τ
  refine (Return.Label.magnetic ha (r := K*s) (by unfold Far; rw [dist_comm]; exact h)).trans ?_
  have he := (hK.2 s hs).trans (ha.regular.axial_antitone (show s ≤ 9*s by omega))
  change 24 * axial ν (K*s) ≤ axial ν s at he
  linarith only [he,ha.axial_pos s]

theorem remote (hK : Shrink τ K) (hs : ((K*s : ℕ):ℝ) ≤ t/4) :
    (s:ℝ) ≤ t/4 :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_left s (by have := hK.1; omega))).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
end

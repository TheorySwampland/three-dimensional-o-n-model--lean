module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance

/-! Place a partner at a fixed axial displacement from a mark.
The whole enlarged cube remains untouched by the initial prefixes.
Translating all partners in the same direction preserves their
mutual distance and controls both cross responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Prediction
open NonGaussian.Threshold (axial axial_pos axial_antitone betaChi_pos free_at_chi
  twoPoint_le_axial_of_norm)
open NonGaussian.Dipole.Label (Far)
open StatisticalMechanics.PhaseDiagram

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N K s : ℕ} {x : Site} {L t : ℝ} {a b c d : Cell N}

def Shift (s : ℕ) (a b : Cell N) : Prop :=
  b.val = a.val + Pi.single 0 (s : ℤ)

theorem Shift.distance (hb : Shift s a b) : dist b.val a.val = s := by
  rw [hb, dist_self_add_left, Threshold.Step.axis_norm]

theorem Shift.parallel (hb : Shift s a b) (hd : Shift s c d) :
    dist b.val d.val = dist a.val c.val := by
  rw [hb,hd,dist_add_right]

theorem shift (hK : Shrink ν K) (hs : 0 < s)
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
  refine le_trans (le_of_eq ?_) (hK.residual free_at_chi hs hvol hp.1 clean
    (a := a) (b := b) (by simp [Critical.mem_box_norm]) hz)
  rw [he]
  rfl

theorem cross (hK : Shrink ν K) (hs : 0 < s) (h : ((K*s : ℕ):ℝ) ≤ dist a.val c.val) :
    response (G N) 1 a c ≤ axial ν s / 2 / 2 := by
  refine (response_le_twoPoint free_at_chi le_rfl a c).trans ?_
  rw [dist_comm,dist_eq_norm] at h
  refine (twoPoint_le_axial_of_norm free_at_chi h).trans ?_
  have he := (hK.2 s hs).trans (axial_antitone free_at_chi (show s ≤ 6*s by omega))
  linarith only [he, axial_pos free_at_chi s]

theorem remote (hK : Shrink ν K) (hs : ((K*s : ℕ):ℝ) ≤ t/4) :
    (s:ℝ) ≤ t/4 :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_left s (by have := hK.1; omega))).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Array.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event

/-! # The eight periodic events of an inner cylinder -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family

open UniqueCFT.Entropy
open Plate (Pose Probe)

variable {n : ℕ} (F : Family n)

/-- The reflected half of the doubled cylinder reflects the y coordinate and
conjugates the reading. The time and transverse x address are preserved. -/
def event (h : ℕ) (i : Chess.Slot) (j : ℤ) : Plate.Event n where
  probe := if i.1 = 0 then F.probe i.2 else (F.probe i.2).conjugate
  pose := if i.1 = 0 then F.pose i.2 else
    (F.pose i.2).swap.mirrorX.swap.move (Pi.single 1 (((2*(h+1):ℕ):ℤ)-1))
  time := F.start i.2 j
  rev := F.rev i.2

theorem event_time (h : ℕ) (i : Chess.Slot) (j : ℤ) :
    (F.event h i j).time = F.start i.2 j := rfl

theorem event_x (h : ℕ) (i : Chess.Slot) (j : ℤ) (z : Sweep.Site) :
    (F.event h i j).pose.atSite z 0 = (F.pose i.2).atSite z 0 := by
  by_cases hi : i.1 = 0 <;>
    simp [event, hi, Pose.atSite_move, Pose.atSite_swap, Pose.atSite_mirrorX]

theorem event_y (h : ℕ) (i : Chess.Slot) (j : ℤ) (z : Sweep.Site) :
    (F.event h i j).pose.atSite z 1 =
      if i.1 = 0 then (F.pose i.2).atSite z 1
      else ((2*(h+1):ℕ):ℤ)-1-(F.pose i.2).atSite z 1 := by
  by_cases hi : i.1 = 0 <;>
    simp [event, hi, Pose.atSite_move, Pose.atSite_swap, Pose.atSite_mirrorX, sub_eq_add_neg, add_comm]

theorem event_region (h : ℕ) (i : Chess.Slot) (j : ℤ) :
    (F.event h i j).probe.region = (F.probe i.2).region := by
  unfold event
  split <;> rfl

variable {F} {T d : ℕ+} {h D E R : ℕ} {τ : ℤ}

theorem Fits.event_across (hf : F.Fits T d h D E R τ) (u : Chess.Slot → ℤ)
    (i : Chess.Slot) (z : Sweep.Site) (hz : z ∈ (F.event h i (u i)).probe.region) :
    |2*((F.event h i (u i)).pose.atSite z 0 - (d.val:ℤ)*i.2.1.val) - (d.val:ℤ)| + 32*R ≤ D := by
  rw [event_region] at hz
  rw [event_x]
  exact hf.across i.2 z hz

theorem Fits.event_height (hf : F.Fits T d h D E R τ) (hr : 2 ≤ R) (u : Chess.Slot → ℤ)
    (i : Chess.Slot) (z : Sweep.Site) (hz : z ∈ (F.event h i (u i)).probe.region) :
    |2*(F.event h i (u i)).pose.atSite z 1 -
      (if i.1 = 0 then (h+1:ℤ) else 3*(h+1:ℤ))| + 30*R ≤ E := by
  rw [event_region] at hz
  have he := hf.height i.2 z hz
  rw [event_y]
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true]
    omega
  · simp only [hi, ite_false, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hb : |2*(F.pose i.2).atSite z 1 - (h+1:ℤ)| ≤ (E:ℤ)-32*R := by omega
    obtain ⟨h₁, h₂⟩ := abs_le.mp hb
    have hc : |2*(2*((h:ℤ)+1)-1-(F.pose i.2).atSite z 1) - 3*((h:ℤ)+1)| ≤ (E:ℤ)-30*R := by
      rw [abs_le]
      omega
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family
end

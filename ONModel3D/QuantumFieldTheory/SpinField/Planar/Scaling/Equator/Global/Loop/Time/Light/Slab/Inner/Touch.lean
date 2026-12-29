module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Rate
import Mathlib.Tactic.Ring

/-! # The two independent translations of the inner events -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Plate (average Budget Gaps)

namespace Family

variable {T d : ℕ+} {h D E q₁ q₂ R m n : ℕ} {τ : ℤ} {F : Family n}

/-- The x and y translations have their own clocks. Only the event
whose independent time varies is tested at the final ordinary gap. -/
def moved (F : Family n) (T d : ℕ+) (h : ℕ)
    (u : Chess.Slot → ℤ) (v w : ℤ) : ℂ :=
  average T (2*d) (Chess.period 2 h) Finset.univ (F.events h u v w)

theorem Fits.moved_zero (hf : F.Fits T d h D E R τ) (hr : 2 ≤ R)
    (hE : E ≤ h+1) (u : Chess.Slot → ℤ) :
    F.moved T d h u 0 0 = F.cell T d h u := by
  rw [F.cell_eq T d h D E R τ hf hr hE,moved,average,events,Plate.north_zero,Plate.east_zero]
  apply congrArg (· * _)
  apply congrArg (fun x : ℝ => (Real.exp x:ℂ))
  change -((T.val:ℝ) * ((2*d.val:ℕ):ℝ) * ((2*(h+1):ℕ):ℝ) * Flat.pressure) = _
  push_cast
  ring

theorem Fits.time_bound (hf : F.Fits T d h D E R τ)
    {u : Chess.Slot → ℤ} {v w : ℤ}
    (ht : ∀ i, 2*|u i| + |v| + |w| ≤ (R:ℤ)) :
    ∀ i, |(F.events h u v w i).time - (τ+((T.val/2:ℕ):ℤ)*i.2.2.val)| ≤ 2*(R:ℤ) := by
  intro i
  have h₀ := abs_le.mp (hf.time i.2)
  have h₁ := ht i
  simp only [abs_eq_max_neg] at h₁
  rw [events_time,start,abs_le]
  split_ifs <;> omega

private theorem to_slot {t : ℤ} {c : ZMod 2}
    (ht : |t - (τ + ((T.val/2:ℕ):ℤ)*c.val)| ≤ 2*(R:ℤ)) :
    ∃ late : Bool, |t - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))| ≤ 2*(R:ℤ) := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · exact ⟨false,by simpa using ht⟩
  · exact ⟨true,by simpa [ZMod.val_one] using ht⟩

variable {p : ℕ} {a : ℝ}

theorem Fits.east_samples (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (hc : Budget n (2*m) T (2*d) (Chess.period 2 h) a m)
    (hr : 2*m ≤ R) (hg : Gaps (2*m) p (2*m) R R fraction)
    {u : Chess.Slot → ℤ} (ht : ∀ i, 2*|u i| ≤ (R:ℤ)) :
    Samples (2*m) (Real.exp m) fraction (fun k : ℤ => F.moved T d h u (p*k) 0) := by
  have hr₀ := hc.reserve.trans hr
  have hv : |(0:ℤ)| ≤ R := by simp
  have htime := hf.time_bound (v := 0) (w := 0) (u := u) (by simpa using ht)
  obtain ⟨hi,hd⟩ := hf.separated g hr₀ u 0 0 hv hv htime
  simp only [moved,events,Plate.north_zero,Plate.east_zero] at htime hi hd ⊢
  refine hc.halves (g.x_window hr) hg (d := d.val) rfl g.x_period_dvd g.x_margin
    (τ := τ) _ xs (fun i => to_slot (T := T) (htime i)) ?_ hi hd
  intro i z hz
  have e : (if i ∈ xs then (d.val:ℤ) else 0) = (d.val:ℤ)*i.2.1.val := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) i.2.1 with h₀ | h₀ <;>
      simp [xs,h₀,ZMod.val_one]
  rw [e]
  have := hf.event_across u i z hz
  omega

theorem Fits.north_samples (hf : F.Fits T d h D E R τ) (g : Geometry T d h D E q₁ q₂ R)
    (hc : Budget n (2*m) T (2*d) (Chess.period 2 h) a m)
    (hr : 2*m ≤ R) (hg : Gaps (2*m) (4*p) (2*m) R R fraction)
    {u : Chess.Slot → ℤ} {v : ℤ} (hv : |v| ≤ R)
    (ht : ∀ i, 2*|u i| + |v| ≤ (R:ℤ)) :
    Samples (2*m) (Real.exp m) fraction (fun l : ℤ => F.moved T d h u v (4*(p:ℤ)*l)) := by
  have hr₀ := hc.reserve.trans hr
  have htime := hf.time_bound (v := v) (w := 0) (u := u) (by simpa using ht)
  obtain ⟨hi,hd⟩ := hf.separated_swap g hr₀ u v 0 hv (by simp) htime
  let A := fun i => (F.events h u v 0 i).swap
  have hpos : ∀ i, ∀ z ∈ (A i).probe.region,
      |2*((A i).pose.atSite z 0 - (if i ∈ ys then ((h+1:ℕ):ℤ) else 0)) - ((h+1:ℕ):ℤ)| +
        30*R ≤ E := by
    intro i z hz
    have hz' : z ∈ (F.event h i (u i)).probe.region := by
      change z ∈ (F.events h u v 0 i).probe.region at hz
      rwa [event_region,← events_region F h u v 0 i]
    have hu := hf.event_height hr₀ u i z hz'
    change |2*((F.events h u v 0 i).pose.swap.atSite z 0 - _) - _| + _ ≤ _
    rw [Pose.atSite_swap,Equiv.swap_apply_left,events_y]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) i.1 with h₀ | h₀ <;>
      simp [ys,h₀,abs_eq_max_neg] at hu ⊢ <;> omega
  have hh := hc.swap.halves (g.y_window hr) hg (d := h+1) rfl g.y_period_dvd g.y_margin
    (τ := τ) A ys (fun i => to_slot (T := T) (htime i)) hpos hi hd
  have he (l : ℤ) : F.moved T d h u v (4*(p:ℤ)*l) =
      average T (Chess.period 2 h) (2*d) Finset.univ (Plate.east A ys (((4*p:ℕ):ℤ)*l)) := by
    rw [moved,Plate.average_swap,events,Plate.north_swap]
    simp only [A,events,Plate.north_zero,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [he]
  exact hh

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end

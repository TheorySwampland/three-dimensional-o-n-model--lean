module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Source
import Mathlib.Tactic.Positivity

/-! Transport the original logarithmic window estimates to a
moving center. All coordinate offsets are measured in integers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Asymptotics Meet Meet.Trajectory
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along)

variable {l : Filter ℕ} {a w : ℕ → ℝ} {B : ℝ}

def atOffset (i : ℕ → ℤ) (s : ℕ × ℤ) := i s.1 + s.2

def view {α : Type*} (i : ℕ → ℤ) (u : ℕ → ℤ → α) (s : ℕ × ℤ) := u s.1 (atOffset i s)

theorem view_after {α : Type*} (i : ℕ → ℤ) (u : ℕ → ℤ → α) (s : ℕ × ℤ) :
    view i u (after s) = u s.1 (atOffset i s+1) := by
  simp only [view,after,atOffset,add_assoc]

theorem into_base (ha : PositiveScale l a) (i : Position l a) (hB : 0 < B) :
    ∃ L > (0:ℝ), ∀ᶠ s in slice l (unitScale a) B,
      ((atOffset i.val s).natAbs:ℝ) ≤ L * window a s.1 := by
  obtain ⟨D,hD,hd⟩ := i.size
  refine ⟨D+B,by positivity,on_slice.mpr ?_⟩
  filter_upwards [hd,window_units ha] with s hs he j hj
  refine (Nat.cast_le.mpr (Int.natAbs_add_le (i.val s) j)).trans ?_
  rw [Nat.cast_add,add_mul]
  exact add_le_add hs (hj.trans (mul_le_mul_of_nonneg_left he.1 hB.le))

theorem along (ha : PositiveScale l a) (hw : PositiveScale l w)
    (hlen : window a =O[l] window w) (i : Position l a) (hB : 0 < B)
    {P : ℕ → ℤ → Prop} (h : Along l w P) :
    ∀ᶠ s in slice l (unitScale a) B, P s.1 (atOffset i.val s) := by
  obtain ⟨L,hL,hl⟩ := into_base ha i hB
  obtain ⟨C,_,hc⟩ := hlen.exists_pos
  filter_upwards [hl,(time_limit l _ B).eventually
    (hc.bound.and (ha.large.and (hw.large.and (h (L*C)))))] with s hs ht
  obtain ⟨hc,ha',hw',h'⟩ := ht
  rw [Real.norm_of_nonneg (zero_le_one.trans ha'),Real.norm_of_nonneg (zero_le_one.trans hw')] at hc
  apply h'
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hc hL.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end

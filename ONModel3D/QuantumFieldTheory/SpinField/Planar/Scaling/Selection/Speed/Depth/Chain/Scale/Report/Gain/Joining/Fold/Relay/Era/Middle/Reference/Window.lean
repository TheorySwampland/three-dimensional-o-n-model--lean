module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Four pinned marks suffice to change the two reference units twice. Both absolute phases and the extra relative depth fit a fixed enlargement of the physical window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

open Network Density.Graph
open Network.Flow (Frame Tuning)
open Lag.Puncture
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {B W : ℝ} {u v : ℤ}

def extra (F : Frame κ) (N : Tuning κ) (j : ℕ) (z : Site) (d₀ : ℕ) (i : Fin 2) (u v : ℤ) :=
  ends z d₀ (Ratio.distance F j (phase F u) N.apart) i ∪
    ends z d₀ (Ratio.distance F j (phase F (u-N.apart)) (u-v).toNat) i

theorem extra_card (F : Frame κ) (N : Tuning κ) (j : ℕ) (z : Site) (d₀ : ℕ) (i : Fin 2)
    (u v : ℤ) : (extra F N j z d₀ i u v).card ≤ 4 :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (ends_card ..) (ends_card ..))

theorem fine_distance (F : Frame κ) (j : ℕ) (u : ℤ) (m : ℕ) :
    Ratio.distance F j (phase F (u-m)) 0 = Ratio.distance F j (phase F u) m := by
  rw [show phase F (u-m) = phase F u - m by unfold phase; omega,distance_shift,Nat.add_zero]

def enlarge (F : Frame κ) (N : Tuning κ) (B : ℝ) :=
  2*B + N.apart + |(F.octave F.ends.unit.val:ℝ)|

theorem phases (F : Frame κ) (N : Tuning κ) (hw : 1 ≤ W)
    (hu : |(u:ℝ)| ≤ B*W) (hv : |(v:ℝ)| ≤ B*W) :
    |(phase F u:ℝ)| ≤ enlarge F N B*W ∧
    |(phase F (u-N.apart):ℝ)| ≤ enlarge F N B*W ∧
    ((u-v).toNat:ℝ) ≤ enlarge F N B*W := by
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N.apart) hw
  have h₂ := le_mul_of_one_le_right (abs_nonneg (F.octave F.ends.unit.val:ℝ)) hw
  have h₃ : ((u-v).toNat:ℝ) ≤ |((u-v:ℤ):ℝ)| := by
    exact_mod_cast (show ((u-v).toNat:ℤ) ≤ |u-v| by have ht := le_abs_self (u-v); have hq := abs_nonneg (u-v); omega)
  rw [Int.cast_sub] at h₃
  have h₄ := abs_sub (u:ℝ) (N.apart:ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N.apart)] at h₄
  simp only [phase,enlarge,Int.cast_sub,Int.cast_natCast]
  have h₅ := abs_nonneg (F.octave F.ends.unit.val:ℝ)
  have h₆ := Nat.cast_nonneg (α := ℝ) N.apart
  constructor
  · refine (abs_sub ..).trans ?_
    linarith only [hu,h₁,h₂,h₆,abs_nonneg (u:ℝ)]
  constructor
  · refine (abs_sub ..).trans ?_
    linarith only [hu,h₁,h₂,h₄,abs_nonneg (u:ℝ)]
  exact (h₃.trans (abs_sub ..)).trans (by linarith only [hu,hv,h₁,h₂,h₅,h₆])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end

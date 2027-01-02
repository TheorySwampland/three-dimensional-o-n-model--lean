module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reserve a linear fraction of every late relay for all requested cuts; the actual depth and the polynomial cutoff remain free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window

open Filter Asymptotics Finset Network Meet Selection.Path
open Real (exp log)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {b D M d k : ℕ} {ρ σ : ℝ}

variable {κ : Type} {F : Flow.Frame κ}

theorem multiply (hb : 1 ≤ b) : Tendsto (fun D : ℕ => D*b) atTop atTop :=
  tendsto_atTop_mono (fun D => Nat.le_mul_of_pos_right D hb) tendsto_id

theorem delayed (hw : PositiveScale l w) (b a : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ 2*depth w b s, i*a ≤ depth w (2*(b+1)*a) s := by
  filter_upwards [hw.upper_depth b] with s hs i hi
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (lower_depth w _ s))
  have hh : (i:ℝ) ≤ 2*((b+1:ℝ)*window w s) := by
    refine (Nat.cast_le (α := ℝ) |>.mpr hi).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hs zero_le_two
  have hx := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) a)
  push_cast at hx ⊢
  exact hx.trans_eq (by ring)

theorem reserve (hw : PositiveScale l w) (F : Flow.Frame κ) (b : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      ((2*depth w b s : ℕ):ℝ) ≤ Lag.Band.span F * depth w D s := by
  have hu := tendsto_natCast_atTop_atTop.const_mul_atTop (Lag.Band.span_pos F)
  filter_upwards [hu.eventually_ge_atTop (2*((b:ℝ)+1))] with D hd
  filter_upwards [hw.upper_depth b,hw.large] with s hs hl
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left hs zero_le_two).trans
    ((mul_assoc ..).symm.trans_le ((mul_le_mul_of_nonneg_right hd (zero_le_one.trans hl)).trans
      ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (lower_depth w D s)
        (Lag.Band.span_pos F).le))))

theorem length (hw : PositiveScale l w) (hD : 1 ≤ D)
    (hd : ∀ᶠ s in l, ((2*depth w b s : ℕ):ℝ) ≤ Lag.Band.span F * depth w D s)
    (hσ : 0 < σ) (d : ℕ) :
    ∀ᶠ s in l, ∀ n, Lag.Band.Cut F d (depth w D s) 0 n →
      2*depth w b s ≤ n ∧ ((2*depth w b s : ℕ):ℝ) ≤ exp (4*σ*depth w D s) := by
  have ht := Whitney.Read.depth_top hw hD
  filter_upwards [hd,ht.eventually (Lag.Band.inside F d),
    ht.eventually (Clock.polynomial (show 0 < 4*σ by positivity) 1 1)] with s hs hc he n hn
  have hm := Nat.cast_le (α := ℝ) |>.mp (hs.trans ((hc 0 (by omega)).2 n hn))
  rw [one_mul,pow_one] at he
  exact ⟨hm,(Nat.cast_le.mpr (hm.trans hn.length)).trans he⟩

theorem late (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hD : 1 ≤ D) :
    Tendsto (fun s => (s,depth w D s)) l (TreeJet.late l (Meet.Weight.actual w J)) := by
  have hi := (Contact.room hw hJ.nonneg hJ.room).interior D
  intro S hS
  change ∀ᶠ s in l, (s,depth w D s) ∈ S
  obtain ⟨r,hr⟩ := Lag.Band.interval.mp (show ∀ᶠ z in TreeJet.late l (Meet.Weight.actual w J), z ∈ S from hS)
  filter_upwards [hr,hi,(Whitney.Read.depth_top hw hD).eventually_ge_atTop r] with s hs hu hl
  exact hs _ (mem_Icc.mpr ⟨hl,hu⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Window
end

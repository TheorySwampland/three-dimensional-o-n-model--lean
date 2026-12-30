module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Proximity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Fees
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Fees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose one dyadic covering charge for all thermal columns by using the common site bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side

open Filter MeasureTheory
open Real UniqueCFT.Entropy.Half UniqueCFT.Entropy.Sweep.Column
open UniqueCFT.Entropy.Sweep.Column.Proximity
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Equator.Window.Pulse
open Equator.Loop.Probe.Straight.Crown

variable {C d K : ℝ}

private theorem proximity (hK : 1 ≤ K) :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : Length.Band, ∀ ω, Tube.Box.Bound Equator.Plane.layer (Surface.record τ) ω C d →
      ∀ {P Q : Set ℂ} {T : Finset ℂ} {L δ : ℝ}, 0 < δ → δ ≤ L → Proximity P Q T L δ K →
      ∀ᶠ k in atTop, Budget (Equator.Plane.layer k) ((Surface.record τ) k) (clip (Equator.Plane.layer k) (position ω) P)
        (clip (Equator.Plane.layer k) (position ω) Q) (E*T.card*(1+log (2+L/δ))) := by
  obtain ⟨F,hF⟩ := exists_net K
  have hl := levelCost_pos
  have hk : 0 < K := zero_lt_one.trans_le hK
  have he : 0 < price siteBound C d := by
    have hm := siteBound_nonneg
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨levelCost * (F.card+1) * (3*price siteBound C d),by positivity,?_⟩
  intro τ ω hw P Q T L δ hd hr hp
  have h := Surface.partition τ
  have hs := (Surface.strip τ).site
  refine fixed_cover (J := Proximity.disks Q T F L δ K) h hs hw (hp.disjoint hd) ?_
    (fun z hz => (show 0 < δ/(5*K) by positivity).trans_le (disk_size hk hd z hz))
    disk_far (fun _ hi => hp.cover hF hk hd hr hi)
  have hn := Nat.cast_le (α := ℝ) |>.mpr (disk_count (Q := Q) (T := T) (F := F)
    (R := L) (δ := δ) (K := K))
  push_cast at hn
  have hs := levels_le (div_pos (hd.trans_le hr) hd)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hs
    (le_add_of_nonneg_right zero_le_one : (F.card:ℝ) ≤ F.card + 1)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hs)) (Nat.cast_nonneg T.card)
  exact (mul_le_mul_of_nonneg_right (hn.trans hu) (show 0 ≤ 3*price siteBound C d by positivity)).trans_eq (by ring)

open Set UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column
open Equator.Loop.Probe.Straight.Side.Column

theorem column_fees (C d : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : Length.Band, ∀ ω, Tube.Box.Bound Equator.Plane.layer (Surface.record τ) ω C d →
      ∀ g : UniqueCFT.Entropy.Sweep.Inner.Far.Column, g.Valid → ∀ r,
        Fees g r Equator.Plane.layer (Surface.record τ) ω (E * g.b ^ (-(1/8) : ℝ)) := by
  obtain ⟨F,hF,hb⟩ := proximity (C := C) (d := d)
    (by norm_num : (1:ℝ) ≤ 10^8)
  have hh := log_nonneg padding_large
  refine ⟨F*4*(17+log padding),by positivity,?_⟩
  intro τ ω hw g hg r P Q hp
  have hd : 0 < g.ρ/10^7 := div_pos hg.depth_pos (by norm_num)
  have hu : g.ρ/10^7 ≤ 20*g.L := by
    linarith only [hg.depth_le,hg.scale,hg.order_end,hg.far_end]
  filter_upwards [hb τ ω hw hd hu hp] with k hk
  refine ⟨hk.disjoint,fun Z hZ => (hk.bound Z hZ).trans ?_⟩
  have ht : ((g.tips r).card : ℝ) ≤ 4 := by exact_mod_cast g.tips_card r
  rw [mul_assoc (F*4)]
  have h₁ := mul_le_mul_of_nonneg_left (growth hg)
    (mul_nonneg hF.le (Nat.cast_nonneg (g.tips r).card))
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hF.le)
    (mul_nonneg (by positivity) (rpow_nonneg hg.edge.1.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Side
end

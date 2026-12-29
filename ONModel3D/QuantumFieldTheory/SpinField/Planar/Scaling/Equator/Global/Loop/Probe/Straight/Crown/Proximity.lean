module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Separated
public import UniqueCFT.Entropy.Loop.Column.ProximityDisk

/-! A fixed dyadic family for each set of column tips and observation frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory
open Real UniqueCFT.Entropy.Half UniqueCFT.Entropy.Sweep.Column
open UniqueCFT.Entropy.Sweep.Column.Proximity
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {K : ℝ}

theorem exists_proximity (h : Tube.Box S U R) (hs : SiteBound S M) (_hc : 0 ≤ C) (hK : 1 ≤ K) :
    ∃ E : ℝ, 0 < E ∧ ∀ ω, Tube.Box.Bound U R ω C d →
      ∀ {P Q : Set ℂ} {T : Finset ℂ} {L δ : ℝ}, 0 < δ → δ ≤ L → Proximity P Q T L δ K →
      ∀ᶠ k in atTop, Budget (U k) (R k) (clip (U k) (position ω) P)
        (clip (U k) (position ω) Q) (E*T.card*(1+log (2+L/δ))) := by
  obtain ⟨F,hF⟩ := exists_net K
  have hl := levelCost_pos
  have hk : 0 < K := zero_lt_one.trans_le hK
  have he : 0 < price M C d := by
    have hm := (abs_nonneg _).trans (hs 0 ∅)
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨levelCost * (F.card+1) * (3*price M C d),by positivity,?_⟩
  intro ω hw P Q T L δ hd hr hp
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
  exact (mul_le_mul_of_nonneg_right (hn.trans hu) (show 0 ≤ 3*price M C d by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end

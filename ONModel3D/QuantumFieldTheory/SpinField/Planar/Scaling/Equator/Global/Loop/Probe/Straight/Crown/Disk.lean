module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Record

/-! A fixed list of disks may include disks smaller than the scale
of the rectangular information bound. On these, the original
entropy of the finitely many sites controls every common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory Finset
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half
open Window.Pulse
open Radial.Tip (Ready ready fixed micro)

variable {S : Finset Sweep.Site → ℝ} {M C d r : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ}

def price (M C d : ℝ) :=
  max (C*9) (2 * ((Sweep.box (512 * max 1 (4*d))).card * M + 1))

theorem price_nonneg (hc : 0 ≤ C) (M d : ℝ) : 0 ≤ price M C d :=
  (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 9)).trans (le_max_left ..)

theorem ready_at (h : Tube.Box S U R) (hs : SiteBound S M) (hw : Tube.Box.Bound U R ω C d)
    (c : ℂ) (hr : 0 < r) :
    ∀ᶠ k in atTop, Ready (U k) (R k) ω (price M C d) c r := by
  by_cases hd : d ≤ r/4
  · filter_upwards [ready hw c hr hd] with k hk A B ha hb hA hB
    have he := hk A B ha hb hA hB
    exact ⟨he.disjoint,fun Z hZ => (he.bound Z hZ).trans (le_max_left ..)⟩
  let K := max 1 (4*d)
  have hk : r < K := (by linarith only [hd] : r < 4*d).trans_le (le_max_right ..)
  have hm := (abs_nonneg _).trans (hs 0 ∅)
  let P := sites ω (Metric.closedBall c r)
  filter_upwards [fixed h hs P,h.finite] with k hf hl A B ha hb hA hB
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hj =>
    by linarith only [hA i hi,hB i hj,hr]
  refine ⟨hdis,fun Z hZ => ?_⟩
  have hp : A \ Z ⊆ P := fun i hi =>
    (mem_sites Metric.isBounded_closedBall).mpr (Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact hA i (mem_sdiff.mp hi).1))
  have he : A ⊆ A.filter (fun i => ‖position ω i - c‖ < 256*K) := fun i hi =>
    mem_filter.mpr ⟨hi,by linarith only [hA i hi,hk,hr]⟩
  have hu := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card (sdiff_subset (s := A) (t := Z))).trans
      ((card_le_card he).trans (site_count ω A c K)))
  refine (micro hl ha hb hdis hZ).trans (le_trans ?_ (le_max_right ..))
  exact mul_le_mul_of_nonneg_left ((hf _ hp).trans
    (add_le_add (mul_le_mul_of_nonneg_right hu hm) le_rfl)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Cost

/-! Compare the actual rooted histories by one rotation of the
lattice. Integrating keeps the common orientation measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.ArcLoop
open Front

variable {N L d r u φ a w M : ℝ} {S : Finset Sweep.Site → ℝ}

theorem history_le (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hu : u ∈ Icc 0 (π/2)) (hl : 2*d*u ≤ L) (hφ : φ ∈ Icc 0 π) (b : Circle) :
    observed d r false b (tracePoint d r u (capRadius d r (π-φ))) ⊆
      Repair.environment (tube' r L ∪ W N L) (pivot u * b) (point r φ) := by
  intro i hi
  rw [mem_observed,h.cap_clock hu,h.past_iff hu] at hi
  have he := cover h hN hr hu hl hi.2
  rw [align_add,align_trace h _ hφ] at he
  exact (Repair.mem_env ((window_tube' ..).union (window_W ..)) ..).mpr ⟨hi.1,he⟩

theorem pressure_le (hs : StripEntropy S M) (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hu : u ∈ Icc 0 (π/2)) (hl : 2*d*u ≤ L) (hφ : φ ∈ Icc 0 π) :
    Repair.pressure S (tube' r L ∪ W N L) (point r φ) ≤ angular S d r u φ := by
  let z := tracePoint d r u (capRadius d r (π-φ))
  let A := tube' r L ∪ W N L
  have hp := (window_tube' r L).union (window_W N L)
  have hi : Integrable (fun b => Repair.score S A (pivot u * b) (point r φ)) orientation :=
    Integrable.of_bound ((Repair.measurable_score S hp).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.score_bound hs.site ..)
  have hj : Integrable (fun b => ArcLoop.score S d r false b z) orientation :=
    Integrable.of_bound ((ArcLoop.measurable_score S d r false).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact ArcLoop.score_bound hs.site ..)
  rw [Repair.pressure,← integral_mul_left_eq_self
    (fun b => Repair.score S A b (point r φ)) (pivot u)]
  refine integral_mono hi hj fun b => hs.submod.increment_antitone
    (history_le h hN hr hu hl hφ b) ?_
  rw [Repair.mem_env hp]
  exact fun h₀ => h₀.1 rfl

def price (S : Finset Sweep.Site → ℝ) (N L a w r : ℝ) :=
  core S a w r + (1 - cos a)⁻¹ * (r^2 * bill S (W N L) L r)

theorem price_nonneg (hs : StripEntropy S M) (hr : 0 < r) (ha : 0 < a)
    (ha' : a ≤ π/2) (hw : 0 ≤ w) (N L : ℝ) : 0 ≤ price S N L a w r :=
  add_nonneg (core_nonneg hs ha.le hw hr) (mul_nonneg (inv_nonneg.mpr (speed_pos ha ha').le)
    (mul_nonneg (sq_nonneg _) (bill_nonneg hs.submod (window_W ..) (W_upper N L) hr L)))

theorem actual (hs : StripEntropy S M) (h : Gap d r) (hN : 0 < N) (hr : N ≤ r)
    (hu : u ∈ Icc 0 (π/2)) (hl : 2*d*u ≤ L) (ha : 0 < a) (ha' : a ≤ π/2)
    (hw : 2*L/r ≤ w) :
    r^2 * band S d r a (π-a) u ≤ price S N L a w r :=
  Front.band_le hs (window_W ..) (W_upper N L)
    ((mul_nonneg (mul_nonneg zero_le_two h.large.le) hu.1).trans hl) ha ha' h.pos hw
    fun _ hφ => pressure_le hs h hN hr hu hl (Ioo_subset_Icc_self hφ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Turn
end

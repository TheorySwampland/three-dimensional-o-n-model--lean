module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Select

/-! The outer interval still dominates the reference window after
moving its center to any position selected by a smaller scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

open Meet.Trajectory (Position)

theorem offsets (hw : PositiveScale l w) (hlen : window α =O[l] window w)
    (i : Position l α) : ∃ B : ℕ, ∀ᶠ s in l, (i.val s).natAbs ≤ depth w B s := by
  obtain ⟨D,hD,hi⟩ := i.size
  obtain ⟨C,_,hc⟩ := hlen.exists_pos
  obtain ⟨B,hB⟩ := exists_nat_ge (D*C)
  refine ⟨B,?_⟩
  filter_upwards [hw.large,hi,hc.bound] with s hs hi' hc'
  rw [Real.norm_of_nonneg (zero_le_one.trans hs)] at hc'
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc') hD
  rw [← mul_assoc] at h
  exact Nat.cast_le.mp (hi'.trans (h.trans
    ((mul_le_mul_of_nonneg_right hB (zero_le_one.trans hs)).trans (Meet.lower_depth w B s))))

private theorem deeper (hw : PositiveScale l w) {n N : ℕ} (h : n ≤ N) :
    ∀ᶠ s in l, depth w n s ≤ depth w N s :=
  hw.large.mono fun _ hs =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (zero_le_one.trans hs))

namespace Chosen

variable (h : Chosen ν hc ε κ L l₀ w y N R S a) (hl : l ≤ l₀)
    (hw : PositiveScale l₀ w) (hlen : window α =O[l] window w) (i : Position l α)
include h hl hw hlen

theorem shift :
    Tendsto (fun s => move (i.val s) s) l l₀ := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  obtain ⟨B,hB⟩ := offsets hw' hlen i
  refine tendsto_iff_eventually.mpr fun P hP => ?_
  filter_upwards [hB,(h.spans P hP).filter_mono hl,h.positions.filter_mono hl,
    (depth_fits h.room B).filter_mono hl] with s hs hp he hr
  let t := move (i.val s) s - a s
  have ht : t ≤ 3*R s+1 ∧ move (i.val s) s = a s+t := by
    unfold t move
    omega
  rw [ht.2]
  exact hp _ ht.1

theorem shifted_room : window α =o[l] fun s => (R (move (i.val s) s):ℝ) := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  obtain ⟨B,hB⟩ := offsets hw' hlen i
  apply hlen.trans_isLittleO
  refine depth_room (R := fun s => R (move (i.val s) s)) hw' fun T => ?_
  filter_upwards [hB,deeper hw' (le_max_left B T),deeper hw' (le_max_right B T),
    (h.buffer (max B T)).filter_mono hl] with s hs hb ht hs'
  exact ht.trans (hs' _ (hs.trans hb))

end Chosen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end

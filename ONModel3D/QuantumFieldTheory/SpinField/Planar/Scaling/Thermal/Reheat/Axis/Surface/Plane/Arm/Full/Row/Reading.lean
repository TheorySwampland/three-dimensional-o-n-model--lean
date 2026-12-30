module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Weak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample
import Mathlib.Tactic.Ring

/-! Retain the digits used by the alignment on one row. The missing
mass is bounded by the same tolerance as the atom restriction, and
convexity upgrades weak approximation to norm approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Loop.Time
open Light (Index Patch mesh)
open Equator.Plane (data word)
open Planar.Recovery.Plane.Hole (Reading)


open Light.Wave (restrictBits)
open Scaling.Selection.Network.Eliminate.Origin.Outside (record_integral)
open Planar.Recovery.Plane.Arm.Full (average average_le average_test compare along inner_lattice
  lattice_convex lattice_total mem_closure_of_weak)

variable (β : ℕ → Band) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)

private def retained (β : ℕ → Band) (i : ℕ) (f : Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) (q : ℕ × ℕ) : Reading where
  s := selected (β i) (i, q)
  f := average (data (sample (β i) q.1)) (selected_subset (β i) (i, q)) (f (i, q))
  le_one := average_le _ _ _ (hf (i, q))

private theorem retained_error (b : Reading) (q : ℕ × ℕ) (hb : b.s ⊆ selected (β i) (i, q)) :
    |(∑ w : Law.Words (i, q), Law.mass β (i, q) w * (b.wave (i, q) w * f (i, q) w)) -
      ∫ σ, b.value σ * (retained β i f hf q).value σ ∂(XY.freeState (β i)).toMeasure| ≤
      2 * (1 / ((depth (β i) (i, q) : ℝ) + 1)) := by
  let T := selected (β i) (i, q)
  let hT := selected_subset (β i) (i, q)
  let μ := data (sample (β i) q.1)
  let A := average μ hT (f (i, q))
  let g (z : UniqueCFT.Entropy.Pattern T) := b.f (restrictBits hb z)
  have hsum : (∑ w : Law.Words (i, q), Law.mass β (i, q) w * (b.wave (i, q) w * f (i, q) w)) =
      ∑ z : UniqueCFT.Entropy.Pattern T, UniqueCFT.Entropy.weight μ z * (g z * A z) := by
    rw [← average_test μ hT (f (i, q)) g]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Reading.wave, dite_eq_left (hb.trans hT)]
    rfl
  have hm : MeasurePreserving Equator.Plane.word (XY.freeState (β i)).toMeasure (data (XY.freeState (β i))).toMeasure :=
    ⟨Scaling.Equator.Plane.measurable_word, by rw [data, ProbabilityMeasure.toMeasure_map]⟩
  have hint : (∫ σ, b.value σ * (retained β i f hf q).value σ ∂(XY.freeState (β i)).toMeasure) =
      ∑ z : UniqueCFT.Entropy.Pattern T, UniqueCFT.Entropy.weight (data (XY.freeState (β i))) z * (g z * A z) := by
    rw [Scaling.Selection.Network.Eliminate.Origin.Outside.record_integral (data (XY.freeState (β i))) hm T (fun z => g z * A z)]
    rfl
  rw [hsum, hint, abs_sub_comm]
  refine (compare (data (XY.freeState (β i))) μ (fun z => g z * A z) fun z => ?_).trans
    (mul_le_mul_of_nonneg_left (depth_spec (β i) (i, q)).2 zero_le_two)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.le_one _)).trans (average_le μ hT _ (hf (i, q)) z)

include hW in
/-- A finite digit reading is arbitrarily close to the row limit. -/
theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Reading, ‖b.lattice (XY.freeState (β i)) - limit β W i f hf‖ < ε := by
  let c (q : ℕ × ℕ) := (retained β i f hf q).lattice (XY.freeState (β i))
  have ht (b : Reading) : Tendsto (fun q => inner ℂ (b.lattice (XY.freeState (β i))) (c q)) W
      (𝓝 (inner ℂ (b.lattice (XY.freeState (β i))) (limit β W i f hf))) := by
    have hz := (along i hW (allowance_limit (β i) (pure i))).const_mul 2
    rw [mul_zero] at hz
    have hs := (along i hW (selected_limit (β i) (pure i))).eventually (eventually_ge_atTop b.s)
    have hd := squeeze_zero_norm' (a := fun q : ℕ × ℕ => 2 * (1 / ((depth (β i) (i, q) : ℝ) + 1)))
      (f := fun q => ((∑ w : Law.Words (i, q), Law.mass β (i, q) w *
        (b.wave (i, q) w * f (i, q) w) : ℝ) : ℂ) - inner ℂ (b.lattice (XY.freeState (β i))) (c q))
      (hs.mono fun q hq => by
        rw [inner_lattice, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact retained_error β i f hf b q hq) hz
    have h := (pair β i f hf hW b).sub hd
    rw [sub_zero] at h
    exact h.congr fun q => sub_sub_cancel _ _
  have hm := mem_closure_of_weak (lattice_total (XY.freeState (β i))) c
    (fun q => (retained β i f hf q).norm_lattice_le_one (XY.freeState (β i)))
    (fun s hs => by obtain ⟨b, rfl⟩ := hs; exact ht b) (lattice_convex (XY.freeState (β i))) (fun q => ⟨_, rfl⟩)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hm ε hε
  exact ⟨b, by rwa [dist_comm, dist_eq_norm] at hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full
end

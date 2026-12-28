module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Trial

/-! The event decomposition in `xy-cft/flux/weaken.md`. Missing signs
are charged to each wall separately. On the remaining event the two
cuts expose four crossings carrying mass at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open MeasureTheory
open Thermal.Ring (inner)

/-- The cluster mass threshold and the three comparison costs. They
are chosen before the dose and the lattice length. -/
structure Cost where
  mass : ℝ
  deletion : ℝ
  single : ℝ
  double : ℝ
  mass_pos : 0 < mass
  deletion_pos : 0 < deletion
  single_pos : 0 < single
  double_pos : 0 < double

namespace Cost

variable (z : Cost)

/-- Conversion from the doubly cut event to the fourth pairing. -/
def factor : ℝ := 16 * z.mass ^ 8 / z.double

theorem factor_pos : 0 < z.factor :=
  div_pos (mul_pos (by norm_num) (pow_pos z.mass_pos _)) z.double_pos

/-- The coefficient of `t^d` after undoing the two-wall normalization. -/
def lower (B : ℕ) (d : ℝ) : ℝ :=
  z.factor * ((((1 / (4 * B : ℝ)) / (4 * B : ℝ)) ^ d / 2) / z.deletion)

theorem lower_pos {B : ℕ} (hB : 8 < B) (d : ℝ) : 0 < z.lower B d := by
  have hf := z.factor_pos
  have hd := z.deletion_pos
  unfold lower
  positivity

theorem lower_mul {B K : ℕ} (hB : 8 < B) (hK : 256 ≤ K) (d : ℝ) :
    z.lower B d * inner B K ^ d = z.factor * (weight B K d / 2 / z.deletion) := by
  have ht := Ring.inner_pos hB hK
  rw [weight, show inner B K / (4 * B : ℝ) / (4 * B : ℝ) =
    (1 / (4 * B : ℝ) / (4 * B : ℝ)) * inner B K by ring,
    Real.mul_rpow (by positivity) ht.le, lower]
  ring

end Cost

variable {Ω : Type*} [MeasurableSpace Ω] {B K : ℕ}

/-- The local deletion bound, four separate missing-sign comparisons,
and the colour and Ginibre comparisons on the graph with both cuts.
The common error can be taken to be the sum of the absolute errors. -/
structure Cut (v : Belt Ω B K) (a : Trial Ω) (z : Cost) (n : ℕ) (β δ : ℝ)
    (cut : ProbabilityMeasure Ω) : Prop where
  finite : IsFiniteMeasure (a.tilt v.spin (v.law n β))
  deletion : (a.critical v n).real a.good ≤
    z.deletion * (a.tilt v.spin (v.law n β)).real a.good
  missing : ∀ k e, (a.tilt v.spin (v.law n β)).real (a.miss k) ≤
    z.single * a.read v.spin (v.law n β) e + δ
  double : (a.tilt v.spin (v.law n β)).real a.success ≤
    z.double * cut.toMeasure.real a.success + δ
  colour : z.mass ^ 8 * cut.toMeasure.real a.success ≤
    pairing v.spin cut (inner B K) n / 16
  ginibre : pairing v.spin cut (inner B K) n ≤ pairing v.spin (v.law n β) (inner B K) n

namespace Cut

variable {v : Belt Ω B K} {a : Trial Ω} {z : Cost} {n : ℕ} {β δ : ℝ}
  {cut : ProbabilityMeasure Ω} (h : Cut v a z n β δ cut)

include h

/-- On the two-cut graph read both endpoint masses, then restore the
cut edges by ferromagnetic comparison. -/
theorem transfer :
    z.factor * (z.double * cut.toMeasure.real a.success) ≤ v.window.pair n β := by
  rw [Cost.factor, ← mul_assoc, div_mul_cancel₀ _ z.double_pos.ne', mul_assoc]
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 16)).mp h.colour |>.trans h.ginibre

/-- The four possible missing colour-sign pairs can all be paid at
either one of the two walls. -/
theorem one_end (e : Bool) :
    (a.tilt v.spin (v.law n β)).real a.good ≤
      4 * (z.single * a.read v.spin (v.law n β) e + δ) +
        (z.double * cut.toMeasure.real a.success + δ) := by
  let μ := a.tilt v.spin (v.law n β)
  have : IsFiniteMeasure μ := h.finite
  have hcover : a.good ⊆ (⋃ k, a.miss k) ∪ a.success := by
    unfold Trial.success
    tauto_set
  refine (measureReal_mono (μ := μ) hcover).trans <| (measureReal_union_le _ _).trans <|
    add_le_add ?_ h.double
  calc
    μ.real (⋃ k, a.miss k) ≤ ∑ k, μ.real (a.miss k) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Bool × Bool, (z.single * a.read v.spin (v.law n β) e + δ) :=
      Finset.sum_le_sum fun k _ => h.missing k e
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

/-- The fixed-index form of Fl12 (1), with all losses displayed. -/
theorem compare {d : ℝ} (hg : weight B K d / 2 ≤ (a.critical v n).real a.good) :
    z.lower B d * inner B K ^ d ≤
      min (z.factor * (4 * z.single) * a.read v.spin (v.law n β) false)
          (z.factor * (4 * z.single) * a.read v.spin (v.law n β) true) +
      v.window.pair n β + z.factor * (5 * δ) := by
  rw [z.lower_mul v.collar v.size, ← min_add_add_right, ← min_add_add_right]
  have hw := mul_le_mul_of_nonneg_left
    ((div_le_iff₀' z.deletion_pos).mpr (hg.trans h.deletion)) z.factor_pos.le
  have hend (e : Bool) := hw.trans (mul_le_mul_of_nonneg_left (h.one_end e) z.factor_pos.le)
  apply le_min
  · linarith only [hend false, h.transfer]
  · linarith only [hend true, h.transfer]

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

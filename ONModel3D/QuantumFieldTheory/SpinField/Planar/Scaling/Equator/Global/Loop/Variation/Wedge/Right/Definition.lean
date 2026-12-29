module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Local
import Mathlib.Tactic.Linarith

/-! At a vertical step the outer-ray loss is nonnegative and
decreases with the distance to the second wall. It is bounded in
integral by the entire mass of one true infinite right angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

def step (r : ℝ) := sharp (π/2) ∪ {z : ℂ | r < z.re ∧ 0 < z.im}

def ray (S : Finset Sweep.Site → ℝ) (r x : ℝ) :=
  inside S (step r) (Complex.mk 0 (-x))

def loss (S : Finset Sweep.Site → ℝ) (r x : ℝ) := Lo S (π/2) x - ray S r x

def total (S : Finset Sweep.Site → ℝ) (r : ℝ) := ∫ x in Ioi 0, loss S r x

theorem measurable_step (r : ℝ) : MeasurableSet (step r) :=
  (measurable_sharp _).union ((measurableSet_lt measurable_const Complex.measurable_re).inter
    (measurableSet_lt measurable_const Complex.measurable_im))

theorem measurable_ray (S : Finset Sweep.Site → ℝ) (r : ℝ) : Measurable (ray S r) :=
  measurable_inside S (K := fun _ => step r) (measurable_snd (measurable_step r))
    (Complex.measurableEquivRealProd.symm.measurable.comp (measurable_const.prodMk measurable_id'.neg))

variable {S : Finset Sweep.Site → ℝ} {M r K : ℝ}

theorem nonneg (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (r x : ℝ) :
    0 ≤ loss S r x := by
  rw [loss, ← Lo_vertical hf]
  exact sub_nonneg.mpr (inside_antitone hs.submod hs.site (measurable_sharp _)
    (measurable_step r) subset_union_left _)

theorem ray_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hr : 0 < r) (x : ℝ) : 0 ≤ ray S r x := by
  let z := Complex.mk 0 (-x)
  let D := (fun w => rotation (-1) w + (z+z)) ⁻¹' step r
  have hd : MeasurableSet D :=
    (measurable_step r).preimage ((rotation (-1)).continuous.measurable.add measurable_const)
  have hp {w : ℂ} (h : w ∈ step r) : 0 < w.re := by
    rcases h with h|h
    · exact ((mem_right_angle _).mp h).2
    exact hr.trans h.1
  have hi : D ⊆ (step r)ᶜ := by
    intro w hw h
    have hn := hp (w := rotation (-1) w + (z+z)) hw
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,Complex.add_re,
      Complex.neg_re,z] at hn
    linarith only [hn,hp h]
  have ht := pressure_antitone hs.submod hs.site hd (measurable_step r).compl hi z
  have hu := pressure_motion (A := D) (B := step r) S (-1) (z+z) (fun _ => Iff.rfl) z
  rw [show rotation (-1) z + (z+z) = z by simp [rotation_apply]] at hu
  rw [pressure_compl,← hu] at ht
  exact (neg_le_self_iff.mp ht).trans (pressure_le_inside hs.submod hs.site he (measurable_step r) z)

theorem integrable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    IntegrableOn (loss S r) (Ioi 0) := by
  have hi := integrable_Lo hs.submod hs.site he hk hh ⟨pi_div_two_pos,le_rfl⟩
  refine hi.mono' ((measurable_Lo S _).sub (measurable_ray S r)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nonneg hs hf r x)]
  exact sub_le_self _ (ray_nonneg hs he hr x)

theorem total_nonneg (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (r : ℝ) :
    0 ≤ total S r := integral_nonneg (nonneg hs hf r)

theorem total_le (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    total S r ≤ stripCeiling S / 2 := by
  rw [← integral_Lo_right hs hf he hk hh]
  exact integral_mono (integrable hs hf he hk hh hr)
    (integrable_Lo hs.submod hs.site he hk hh ⟨pi_div_two_pos,le_rfl⟩)
    (fun x => sub_le_self _ (ray_nonneg hs he hr x))

theorem order (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) : AntitoneOn (total S) (Ioi 0) := by
  intro x hx y hy h
  refine integral_mono (integrable hs hf he hk hh hy) (integrable hs hf he hk hh hx) fun u => ?_
  exact sub_le_sub_left (inside_antitone hs.submod hs.site (measurable_step y) (measurable_step x)
    (union_subset_union_right _ (fun _ hz => ⟨h.trans_lt hz.1,hz.2⟩)) _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge.Right
end

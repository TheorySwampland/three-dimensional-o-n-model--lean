module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Countable convex combinations of the measured entropies.
Every fixed bounded window commutes with the sum. In particular
each contact is a sum of nonnegative terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series

open Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

abbrev Data := Finset Sweep.Site → ℝ

def coeff (n : ℕ) : ℝ := (1/2:ℝ)^n * (1/2:ℝ)

theorem coeff_pos (n : ℕ) : 0 < coeff n := by unfold coeff; positivity

theorem total : HasSum coeff 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_right (1/2:ℝ)
  unfold coeff
  convert h using 1
  norm_num

def blend (b : ℕ → Length.Band) : Data :=
  fun A => ∑' n, coeff n * entropy (b n) A

def Reads (b : ℕ → Length.Band) (F : Data → ℝ) : Prop :=
  HasSum (fun n => coeff n * F (entropy (b n))) (F (blend b))

variable {b : ℕ → Length.Band} {F G : Data → ℝ}

theorem Reads.add (h : Reads b F) (k : Reads b G) : Reads b (fun S => F S + G S) := by
  unfold Reads at *
  simpa only [mul_add] using h.add k

theorem Reads.sub (h : Reads b F) (k : Reads b G) : Reads b (fun S => F S - G S) := by
  unfold Reads at *
  simpa only [mul_sub] using h.sub k

theorem Reads.le (h : Reads b F) (k : Reads b G)
    (he : ∀ n, F (entropy (b n)) ≤ G (entropy (b n))) : F (blend b) ≤ G (blend b) :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_left (he n) (coeff_pos n).le) h k

theorem Reads.eq (h : Reads b F) (k : Reads b G)
    (he : ∀ n, F (entropy (b n)) = G (entropy (b n))) : F (blend b) = G (blend b) :=
  le_antisymm (h.le k fun n => (he n).le) (k.le h fun n => (he n).ge)

theorem Reads.one (h : Reads b F) (i : ℕ)
    (he : ∀ n, 0 ≤ F (entropy (b n))) : coeff i * F (entropy (b i)) ≤ F (blend b) :=
  le_hasSum h i (fun n _ => mul_nonneg (coeff_pos n).le (he n))

variable (b)

theorem constant (c : ℝ) : Reads b (fun _ => c) := by
  unfold Reads
  simpa only [one_mul] using total.mul_right c

theorem term (β : Length.Band) (A : Finset Sweep.Site) : |entropy β A| ≤ A.card * siteBound := by
  simpa only [Finset.union_empty,(strip β).empty,sub_zero] using
    (strip β).site.abs_union_sub_le A ∅

theorem value (A : Finset Sweep.Site) : Reads b (fun S => S A) := by
  unfold Reads blend
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (coeff_pos n).le ((strip (b n)).nonneg A)) ?_
    (total.mul_right (A.card * siteBound)).summable
  exact fun n => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (term (b n) A)) (coeff_pos n).le

theorem laws : StripEntropy (blend b) siteBound where
  submod A B :=
    ((value b _).add (value b _)).le ((value b _).add (value b _))
      fun n => (strip (b n)).submod A B
  translate u A := (value b _).eq (value b _) fun n => entropy_translation (b n) u A
  nonneg A := (constant b 0).le (value b A) fun n => (strip (b n)).nonneg A
  site i A := by
    have h := (value b (insert i A)).sub (value b A)
    exact abs_le.mpr ⟨(constant b (-siteBound)).le h fun n =>
      (abs_le.mp ((strip (b n)).site i A)).1,
      h.le (constant b siteBound) fun n => (abs_le.mp ((strip (b n)).site i A)).2⟩
  empty := (value b ∅).eq (constant b 0) fun n => (strip (b n)).empty
  triangle A B h :=
    (value b _).le ((value b A).add (value b B)) fun n => (strip (b n)).triangle A B h

theorem monotone : ExteriorMonotone (blend b) := by
  intro A B U V ha hu hd
  exact (((value b A).add (value b B)).sub (value b _)).le
    (((value b U).add (value b V)).sub (value b _))
    fun n => (partition (b n)).exterior A B U V ha hu hd

theorem flip : Inner.FlipInvariant (blend b) :=
  fun A => (value b _).eq (value b A) fun n => entropy_reflection (b n) A

theorem sample {A : Set ℂ} (hA : Sweep.Window A) :
    Reads b (fun S => Sweep.average S A) := by
  let F (i : ℕ) (ω : Circle × ℂ) := coeff i * entropy (b i) (sites ω A)
  let bound (i : ℕ) (ω : Circle × ℂ) := coeff i * ((sites ω A).card * siteBound)
  have h : HasSum (fun i => ∫ ω, F i ω ∂Sweep.law) (Sweep.average (blend b) A) := by
    refine hasSum_integral_of_dominated_convergence (f := fun ω => blend b (sites ω A))
      bound (fun i => ((integrable_sites (entropy (b i)) hA).const_mul _).aestronglyMeasurable)
      (fun i => .of_forall fun ω => ?_) (.of_forall fun ω => (total.mul_right _).summable)
      (integrable_sites (fun X => ∑' i, coeff i * (X.card * siteBound)) hA)
      (.of_forall fun ω => value b _)
    change ‖coeff i * entropy (b i) (sites ω A)‖ ≤ coeff i * ((sites ω A).card * siteBound)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (coeff_pos _)]
    exact mul_le_mul_of_nonneg_left (term _ _) (coeff_pos i).le
  unfold Reads
  simpa only [F,Sweep.average,integral_const_mul] using h

theorem tube_read (r u : ℝ) : Reads b (fun S => cost S r u) :=
  sample b (window_tube _ _ _)

theorem contact_le (i : ℕ) (r u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    coeff i * contact (entropy (b i)) r u v ≤ contact (blend b) r u v := by
  have h := (((tube_read b r u).add (tube_read b r v)).sub (tube_read b r 0)).sub
    (tube_read b r (u+v))
  rw [contact_eq_cost (entropy_translation (b i)) r hu hv,
    contact_eq_cost (laws b).translate r hu hv,← cost_zero,← cost_zero]
  apply h.one
  intro n
  rw [cost_zero,← contact_eq_cost (entropy_translation (b n)) r hu hv]
  exact contact_nonneg (strip _).submod (entropy_translation _) r hu hv

theorem excess_le (i : ℕ) (r u : ℝ) (hu : 0 ≤ u) :
    coeff i * excess (entropy (b i)) r u ≤ excess (blend b) r u := by
  have hl (S : Data) (h : StripEntropy S siteBound) :=
    tendsto_contact h.submod h.translate h.nonneg r hu
  refine le_of_tendsto_of_tendsto ((hl _ (strip (b i))).const_mul _) (hl _ (laws b)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
  exact contact_le b i r u v hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entropy of one branch of the measured digits

Apply the operator bound at any angles with the given digits. The left
side does not depend on their choice. The right side contains the
relative entropy of the ends and the logarithm of the kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer data sample block)
open Amplitude.Schmidt (compress mix)

variable {n k : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {m : Config} {V : ℝ}
  {F : Config → ℝ}

/-- Relative entropy of the two ends at fixed measured angles. -/
def price (n : ℕ) (Z A B : Finset Sweep.Site) (m : Config) : ℝ :=
  ∫ x, ∫ y, wave n Z A B (pair A B m x y) ^ 2 *
    Real.log (wave n Z A B (pair A B m x y) ^ 2)
      ∂(cube n).law (flat Z) (flat B) m ∂(cube n).law (flat Z) (flat A) m

/-- Positive excess of the logarithm of the kernel over a level. -/
def above (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (σ : Config) : ℝ :=
  max 0 (Real.log (kernel n Z A B T σ) - V)

/-- Conditional average of that excess at fixed measured angles. -/
def tail (n : ℕ) (Z A B : Finset Sweep.Site) (T : Finset Site) (V : ℝ) (m : Config) : ℝ :=
  ∫ x, ∫ y, ∫ t, wave n Z A B (pair A B m x y) * kernel n Z A B T (blend T t (pair A B m x y)) *
    above n Z A B T V (blend T t (pair A B m x y)) ∂(cube n).law (flat Z) T m
      ∂(cube n).law (flat Z) (flat B) m ∂(cube n).law (flat Z) (flat A) m

/-- Error factor at digit depth `k`. -/
def defect (n k : ℕ) : ℝ := Real.exp (9 * (rate n * width k)) - 1

section Record

variable (c : Cut n Z A B T)

include c

/-- The two ends of the glued configuration at a fixed record. -/
theorem glue_left {f : Config → ℝ}
    (hf : DependsOn f ((flat Z ∪ flat A ∪ T : Finset Site) : Set Site)) (m x y t : Config) :
    f (blend (flat A) x (blend T t m)) = f (blend T t (pair A B m x y)) := by
  obtain ⟨h₁,h₂,h₃⟩ := record_apart c
  refine hf fun i hi => ?_
  rcases Finset.mem_union.mp hi with hi|hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · rw [blend_of_notMem (Finset.disjoint_left.mp (flat_disjoint c.left) hi),
        blend_of_notMem (Finset.disjoint_left.mp h₁ hi),
        blend_of_notMem (Finset.disjoint_left.mp h₁ hi),pair_record c m x y i hi]
    rw [blend_of_mem hi,blend_of_notMem (Finset.disjoint_left.mp h₂ hi),pair_left c m x y i hi]
  rw [blend_of_notMem (Finset.disjoint_right.mp h₂ hi),blend_of_mem hi,blend_of_mem hi]

theorem glue_right {f : Config → ℝ}
    (hf : DependsOn f ((flat Z ∪ flat B ∪ T : Finset Site) : Set Site)) (m x y t : Config) :
    f (blend (flat B) y (blend T t m)) = f (blend T t (pair A B m x y)) := by
  obtain ⟨h₁,h₂,h₃⟩ := record_apart c
  refine hf fun i hi => ?_
  rcases Finset.mem_union.mp hi with hi|hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · rw [blend_of_notMem (Finset.disjoint_left.mp (flat_disjoint c.right) hi),
        blend_of_notMem (Finset.disjoint_left.mp h₁ hi),
        blend_of_notMem (Finset.disjoint_left.mp h₁ hi),pair_record c m x y i hi]
    rw [blend_of_mem hi,blend_of_notMem (Finset.disjoint_left.mp h₃ hi),pair_right m x y i hi]
  rw [blend_of_notMem (Finset.disjoint_right.mp h₃ hi),blend_of_mem hi,blend_of_mem hi]

omit c in
theorem amplitude_norm {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    (s t : Finset ι) : ∑ i, ∑ j, amplitude ν s t i j ^ 2 = 1 := by
  have h (i : UniqueCFT.Entropy.Pattern s) : ∑ j, amplitude ν s t i j ^ 2 =
      UniqueCFT.Entropy.weight ν i := by
    rw [UniqueCFT.Entropy.weight,← sum_inter_cylinder ν t (measurableSet_cylinder i)]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt measureReal_nonneg
  simp only [h,sum_weight]

theorem branch (hp : UniqueCFT.Entropy.weight (data (sample n)) (cell k Z m) ≠ 0) (hV : 0 ≤ V) :
    UniqueCFT.Entropy.entropy (reduction (PinnedLaw (data (sample n)) (cell k Z m))
      (block k A) (block k B)) ≤
      9 * V * min 1 (price n Z A B m + 2 * defect n k) + 17 * Real.exp (-V) +
        4 * defect n k ^ 2 * Real.log (Fintype.card (UniqueCFT.Entropy.Pattern (block k A))) +
          16 * tail n Z A B T V m := by
  obtain ⟨f,g,hf,hg,pf,pg,df,dg,he⟩ := kernel_split c
  let a : Config → Config → ℝ := fun t x => f (blend (flat A) x (blend T t m))
  let b : Config → Config → ℝ := fun t y => g (blend (flat B) y (blend T t m))
  have hb (S : Finset Site) : Continuous fun p : Config × Config => blend S p.2 (blend T p.1 m) :=
    (continuous_blend S).comp (continuous_snd.prodMk ((continuous_fill_left T m).comp continuous_fst))
  have hab (t x y : Config) : a t x * b t y = kernel n Z A B T (blend T t (pair A B m x y)) := by
    change f _ * g _ = _
    rw [glue_left c df m x y t,glue_right c dg m x y t,he]
  have hm : mix ((cube n).law (flat Z) T m) a b = fun x y => wave n Z A B (pair A B m x y) := by
    funext x y
    rw [mix]
    simp only [hab]
    exact resolve_pair c m x y
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_kernel n Z A B T).continuousOn
  have i₁ := (cube n).law_probability (record_apart c).1 m
  have i₂ := (cube n).law_probability (flat_disjoint c.left) m
  have i₃ := (cube n).law_probability (flat_disjoint c.right) m
  have hε : 0 ≤ 9 * (rate n * width k) :=
    mul_nonneg (by norm_num) (mul_nonneg (rate_nonneg n) (width_nonneg k))
  have hw := wave_norm c m
  have hbound := Amplitude.Schmidt.bound_of_factor (τ := (cube n).law (flat Z) T m)
    (μ := (cube n).law (flat Z) (flat A) m) (ν := (cube n).law (flat Z) (flat B) m)
    (q := cell k A) (r := cell k B) (a := a) (b := b) (L := L) (V := V)
    (ε := 9 * (rate n * width k))
    (G := amplitude (PinnedLaw (data (sample n)) (cell k Z m)) (block k A) (block k B))
    (measurable_cell k A) (measurable_cell k B) (hf.comp (hb _)).measurable
    (hg.comp (hb _)).measurable (fun t x => (pf _).le) (fun t y => (pg _).le)
    (fun t x y => by
      rw [hab]
      exact (Real.le_norm_self _).trans (hL _ trivial))
    (by rw [hm]; exact hw) (amplitude_norm _ _ _) hε hV
    (fun i j => by
      rw [hm]
      have h := state_near c hp i j
      refine ⟨?_,h.1⟩
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.2)
  simp only [hab,hm] at hbound
  exact hbound

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end

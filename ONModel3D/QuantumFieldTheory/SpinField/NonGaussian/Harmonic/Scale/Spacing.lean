module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Sum

/-! A log-sized allowance for ordered words and a linear allowance for general separated words. The distances here are in lattice units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale

open Filter MeasureTheory Threshold
open Qualification (amplitude amplitude_pos)
open Long.Profile (gain Selected Bounds)
variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x : ι → Site} {R r i j v : ℕ} {t δ ε C ρ γ η : ℝ}

def Gap (x : ι → Site) (t : ℝ) :=
  ∀ i j, i ≠ j → t ≤ dist (x i) (x j)

def Ordered (x : ι → Site) (t : ℝ) :=
  ∃ a : Fin 3, ∀ i j, i ≠ j → t ≤ |(x i a:ℝ) - x j a|

theorem Gap.injective (h : Gap x t) (ht : 0 < t) : Function.Injective x :=
  fun i j he => by_contra fun hij => (ht.trans_le (h i j hij)).ne (dist_eq_zero.mpr he).symm

theorem Ordered.gap (h : Ordered x t) : Gap x t := by
  obtain ⟨a,ha⟩ := h
  exact fun i j hij => (ha i j hij).trans (QFTInfra.LatticeMaximalCorrelation.coord_le_dist ..)

variable [Fintype ι]

theorem Ordered.sum (h : Ordered x t) (ht : 0 < t) (i : ι) :
    (∑ j, t / dist (x i) (x j)) ≤ 2 * height (Fintype.card ι) := by
  classical
  obtain ⟨a,ha⟩ := h
  let f (j : ι) := (x j a:ℝ)
  let D (j) := dist (x i) (x j)
  let T := Finset.univ.erase i
  have hm (j : ι) : |f i - f j| ≤ D j := QFTInfra.LatticeMaximalCorrelation.coord_le_dist ..
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),dist_self,div_zero,add_zero,
    ← Finset.sum_filter_add_sum_filter_not T (fun j => f j ≤ f i),two_mul]
  refine add_le_add (one_side _ (fun j => f i-f j) D ht ?_ ?_ ?_)
    (one_side _ (fun j => f j-f i) D ht ?_ ?_ ?_)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    rw [← abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact ha i j (Ne.symm (Finset.mem_erase.mp h₁).1)
  · exact fun j _ => (le_abs_self _).trans (hm j)
  · intro j _ k _ hjk
    rw [sub_sub_sub_cancel_left]
    exact ha k j hjk.symm
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    rw [← abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h₂))]
    exact ha j i (Finset.mem_erase.mp h₁).1
  · intro j _
    exact (le_abs_self _).trans ((abs_sub_comm ..).trans_le (hm j))
  intro j _ k _ hjk
  rw [sub_sub_sub_cancel_right]
  exact ha j k hjk

theorem Gap.sum (h : Gap x t) (ht : 0 < t) (i : ι) :
    (∑ j, t / dist (x i) (x j)) ≤ Fintype.card ι := by
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_).trans_eq (by simp)
  by_cases he : i = j
  · simp [he]
  exact (div_le_one (ht.trans_le (h i j he))).mpr (h i j he)

theorem sparse (h : Gap x t) (ht : 0 < t)
    (hs : ∀ i, (∑ j, t / dist (x i) (x j)) ≤ C)
    (hr : (r:ℝ)*C ≤ ε*t) : Sparse x r ε := by
  refine ⟨h.injective ht,fun i => ?_⟩
  apply le_of_mul_le_mul_right _ ht
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg r)).trans hr)
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale
end

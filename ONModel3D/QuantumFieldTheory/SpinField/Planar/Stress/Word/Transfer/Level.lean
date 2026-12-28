module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.CutFamily
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! Two lattice mirrors in a prescribed physical gap, including cuts with one empty side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {m : ℕ} {a : Spacing} {δ : ℝ} {n : Normal}
  {x : Fin m → Site} {S : Finset (Fin m)} {d p : ℤ}

/-- Each group is at least `2 * p` in height from its bounding mirror.
The two mirror levels are `d` and `d - 2 * p`. -/
structure Levels (a : Spacing) (δ : ℝ) (n : Normal) (x : Fin m → Site)
    (S : Finset (Fin m)) (d p : ℤ) : Prop where
  lower : δ / 16 ≤ (p : ℝ) * a.val
  upper : (p : ℝ) * a.val ≤ δ / 8
  high : ∀ i ∈ S, d + 2 * p ≤ n.ht (x i)
  low : ∀ i ∉ S, n.ht (x i) ≤ d - 4 * p
  anchor : d = 0 ∨ ∃ i, d = n.ht (x i) + 4 * p ∨ d = n.ht (x i) - 2 * p

theorem levels (ha : 16 * a.val ≤ δ)
    (hgap : ∀ i ∈ S, ∀ j ∉ S, δ ≤ a.val * ((n.ht (x i) - n.ht (x j) : ℤ) : ℝ)) :
    ∃ d p, Levels a δ n x S d p := by
  let p := ⌈(δ / 16) / a.val⌉
  have hlow : δ / 16 ≤ (p : ℝ) * a.val := (div_le_iff₀ a.property).mp (Int.le_ceil _)
  have hupp : (p : ℝ) * a.val ≤ δ / 8 := by
    have h : (p : ℝ) - 1 < (δ / 16) / a.val := by
      exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
    rw [lt_div_iff₀ a.property] at h
    linarith
  by_cases hc : (Sᶜ : Finset (Fin m)).Nonempty
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Sᶜ (fun i => n.ht (x i)) hc
    refine ⟨n.ht (x j) + 4 * p, p, hlow, hupp, ?_, ?_, .inr ⟨j, .inl rfl⟩⟩
    · intro i hi
      have h := hgap i hi j (Finset.mem_compl.mp hj)
      rw [Int.cast_sub] at h
      have hδ : 0 < δ := lt_of_lt_of_le (mul_pos (by norm_num) a.property) ha
      suffices (n.ht (x j) : ℝ) + 4 * p + 2 * p ≤ n.ht (x i) by exact_mod_cast this
      apply (mul_le_mul_iff_left₀ a.property).mp
      linarith
    · intro i hi
      rw [add_sub_cancel_right]
      exact hmax i (Finset.mem_compl.mpr hi)
  have hfull (i : Fin m) : i ∈ S :=
    Classical.byContradiction fun h => hc ⟨i, Finset.mem_compl.mpr h⟩
  by_cases hs : S.Nonempty
  · obtain ⟨j, _, hmin⟩ := Finset.exists_min_image S (fun i => n.ht (x i)) hs
    refine ⟨n.ht (x j) - 2 * p, p, hlow, hupp, ?_,
      fun i hi => (hi (hfull i)).elim, .inr ⟨j, .inr rfl⟩⟩
    intro i hi
    rw [sub_add_cancel]
    exact hmin i hi
  exact ⟨0, p, hlow, hupp, fun i hi => (hs ⟨i, hi⟩).elim,
    fun i hi => (hi (hfull i)).elim, .inl rfl⟩

theorem Levels.rad (h : Levels a δ n x S d p) {r : ℕ}
    (hr : 16 * a.val * r ≤ δ) : (r : ℤ) ≤ p := by
  have h' : (r : ℝ) ≤ p := (mul_le_mul_iff_left₀ a.property).mp (by linarith [h.lower])
  exact_mod_cast h'

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

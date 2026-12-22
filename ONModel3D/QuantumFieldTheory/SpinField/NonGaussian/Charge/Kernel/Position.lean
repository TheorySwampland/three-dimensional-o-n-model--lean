module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Harmonic

/-! Move a displacement to the first coordinate axis. Zero-level
coordinate mirrors remove signs. Two diagonal mirrors then transfer
the last two coordinates to the first, preserving the one-norm.
This argument applies equally to the first and second harmonic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

theorem harmonic_reflect_zero (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) (i : Fin 3) :
    harmonic ν n (axisReflection i 0 x) = harmonic ν n x := by
  have h (v : Site) : harmonic ν n (axisReflection i 0 v) ≤ harmonic ν n v := by
    have hs := harmonic_axis hβ hν hn i 0 (u := 0) (v := v) (by simp only [Pi.zero_apply]; omega)
    simpa only [zero_sub,harmonic_neg hβ hν] using hs
  have he : axisReflection i 0 (axisReflection i 0 x) = x := by
    rw [← QFTInfra.LatticeMaximalCorrelation.Normal.axis_mirror]
    exact QFTInfra.LatticeMaximalCorrelation.Normal.mirror_mirror _ _ _
  have hrev := h (axisReflection i 0 x)
  rw [he] at hrev
  exact le_antisymm (h x) hrev

theorem harmonic_abs (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) :
    harmonic ν n (fun i => |x i|) = harmonic ν n x := by
  let fixSign (i : Fin 3) (v : Site) := Function.update v i |v i|
  have h (i : Fin 3) (v : Site) : harmonic ν n (fixSign i v) = harmonic ν n v := by
    rcases le_total 0 (v i) with hi | hi
    · simp [fixSign,abs_of_nonneg hi]
    · simpa only [fixSign,abs_of_nonpos hi,axisReflection,zero_sub] using
        harmonic_reflect_zero hβ hν hn v i
  have he : (fun i => |x i|) = fixSign 2 (fixSign 1 (fixSign 0 x)) := by
    funext i
    fin_cases i <;> simp [fixSign]
  rw [he,h,h,h]

theorem harmonic_transfer (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (i j : Fin 3) (hij : i ≠ j) (x : Site)
    (hi : 0 ≤ x i) (hj : 0 ≤ x j) :
    harmonic ν n (diagonalReflection i j (-1) (x i) x) ≤ harmonic ν n x := by
  have hs := harmonic_diagonal hβ hν hn i j hij (-1) (.inr rfl) (x i) (u := 0) (v := x)
    (.inl (by simp only [Pi.zero_apply]; omega))
  simpa only [zero_sub,harmonic_neg hβ hν] using hs

theorem harmonic_one_norm (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) :
    harmonic ν n (Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ)) ≤ harmonic ν n x := by
  let y : Site := fun i => |x i|
  let z := diagonalReflection 0 1 (-1) (y 0) y
  have h₁ : harmonic ν n z ≤ harmonic ν n y :=
    harmonic_transfer hβ hν hn 0 1 (by decide) y (abs_nonneg _) (abs_nonneg _)
  have hz : z 0 = |x 0| + |x 1| := by simp [z,y,diagonalReflection]
  have h₂ := harmonic_transfer hβ hν hn 0 2 (by decide) z
    (by rw [hz]; positivity) (by simp [z,y,diagonalReflection])
  have he : diagonalReflection 0 2 (-1) (z 0) z =
      Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
    funext i
    fin_cases i <;> simp [z,y,diagonalReflection,Fin.sum_univ_three]
  rw [he] at h₂
  exact (h₂.trans h₁).trans_eq (harmonic_abs hβ hν hn x)

theorem harmonic_axis_le (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) {r : ℕ} {x : Site} (h : (∑ i, (x i).natAbs) ≤ r) :
    harmonic ν n (Pi.single 0 (r : ℤ)) ≤ harmonic ν n x := by
  let t := ∑ i, (x i).natAbs
  let y : Site := Pi.single 0 (t : ℤ)
  have ht : t ≤ r := h
  have hs := harmonic_axis hβ hν hn 0 ((r : ℤ) + t) (u := 0) (v := y)
    (.inl (by simp only [y,Pi.zero_apply,Pi.single_eq_same]; omega))
  have he : axisReflection 0 ((r : ℤ) + t) y = Pi.single 0 (r : ℤ) := by
    funext i
    by_cases hi : i = 0
    · simp [axisReflection,y,hi]
    · simp [axisReflection,y,hi]
  rw [he,zero_sub,zero_sub,harmonic_neg hβ hν,harmonic_neg hβ hν] at hs
  exact hs.trans (harmonic_one_norm hβ hν hn x)

theorem kernel_axis_le (hν : IsFreeBoundaryState betaChi ν) {u : ℕ} {z : Site}
    (h : (∑ i, (z i).natAbs) ≤ u) : kernel ν (Pi.single 0 (u : ℤ)) ≤ kernel ν z :=
  harmonic_axis_le Threshold.betaChi_pos.le hν (.inr rfl) h

theorem twoPoint_axis_le (hν : IsFreeBoundaryState betaChi ν) {u : ℕ} {z : Site}
    (h : (∑ i, (z i).natAbs) ≤ u) : twoPoint ν (Pi.single 0 (u : ℤ)) ≤ twoPoint ν z := by
  simpa only [harmonic_one] using harmonic_axis_le Threshold.betaChi_pos.le hν (.inl rfl) h

theorem axial_le_kernel (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    axial ν (∑ i, (x i).natAbs) ≤ kernel ν x := kernel_axis_le hν le_rfl

theorem kernel_bounds (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    axial ν (∑ i, (x i).natAbs) ≤ kernel ν x ∧
      kernel ν x ≤ axial ν (Finset.univ.sup fun i => (x i).natAbs) :=
  ⟨axial_le_kernel hν x,kernel_le_axial_sup hν x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

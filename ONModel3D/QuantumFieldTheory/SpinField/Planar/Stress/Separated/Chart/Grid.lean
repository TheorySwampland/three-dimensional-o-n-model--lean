module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Cut

/-!
# Arithmetic nodes on the physical lattice

Two progressions of the same step fit respectively in the intervals
`[0,s]` and `[s/2,2s]`. Their interpolation costs have a common
exponential bound independent of the spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Finset Function


/-- Complex coordinate corresponding to an integer lattice displacement. -/
def scaled (a : Spacing) (j : ℤ) : ℂ := (((j : ℝ) * a.val : ℝ) : ℂ)

/-- The integer index of a lattice coordinate, arbitrary off the lattice. -/
def index (a : Spacing) : ℂ → ℤ := invFun (scaled a)

@[simp] theorem index_scaled (a : Spacing) (j : ℤ) : index a (scaled a j) = j := by
  refine leftInverse_invFun (f := scaled a) ?_ j
  intro i j h
  have he := mul_right_cancel₀ a.property.ne' (Complex.ofReal_injective h)
  exact_mod_cast he

@[simp] theorem scaled_zero (a : Spacing) : scaled a 0 = 0 := by simp [scaled]

@[simp] theorem index_zero (a : Spacing) : index a 0 = 0 := by
  simpa using index_scaled a 0

@[simp] theorem norm_scaled (a : Spacing) (j : ℤ) : ‖scaled a j‖ = |(j : ℝ) * a.val| := by
  simp only [scaled, Complex.norm_real, Real.norm_eq_abs]

/-- Physical lattice coordinates in the closed disk of radius `s`. -/
def Grid (a : Spacing) (s : ℝ) : Set ℂ := {z | scaled a (index a z) = z ∧ ‖z‖ ≤ s}

variable {a : Spacing} {s : ℝ} {m j : ℕ}

theorem scaled_mem {i : ℤ} (hi : |(i : ℝ) * a.val| ≤ s) : scaled a i ∈ Grid a s :=
  ⟨by simp, by simpa using hi⟩

theorem index_bound {z : ℂ} (hz : z ∈ Grid a s) : |(index a z : ℝ) * a.val| ≤ s := by
  rw [← norm_scaled, hz.1]
  exact hz.2

/-- The integer step between successive nodes. -/
def skip (a : Spacing) (s : ℝ) (m : ℕ) : ℕ := ⌊s / (m * a.val)⌋₊

/-- The physical step between successive nodes. -/
def stride (a : Spacing) (s : ℝ) (m : ℕ) : ℝ := (skip a s m : ℝ) * a.val

theorem stride_bounds (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) :
    0 < stride a s m ∧ s / 2 ≤ m * stride a s m ∧ m * stride a s m ≤ s := by
  have ha : 0 < a.val := a.property
  have hp : 0 < (m : ℝ) * a.val := by positivity
  have hs := hp.trans_le h
  have hk : 0 < skip a s m := Nat.floor_pos.mpr ((one_le_div hp).mpr h)
  have hk' : (1 : ℝ) ≤ skip a s m := by exact_mod_cast hk
  have hl : s / ((m : ℝ) * a.val) < (skip a s m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (skip a s m : ℝ) ≤ s / ((m : ℝ) * a.val) := Nat.floor_le (by positivity)
  unfold stride
  refine ⟨by positivity, ?_, ?_⟩
  · have hlo := (div_le_iff₀ hp).mp (hl.le.trans (show (skip a s m : ℝ) + 1 ≤
      2 * (skip a s m : ℝ) by linarith))
    linarith only [hlo]
  · linarith only [(le_div_iff₀ hp).mp hu]

theorem centered_node (a : Spacing) (s : ℝ) (m j : ℕ) :
    node 0 (stride a s m) j = scaled a (j * (skip a s m : ℤ)) := by
  simp [node, stride, scaled, mul_assoc]

theorem shifted_node (a : Spacing) (s : ℝ) (m j : ℕ) :
    node (m * stride a s m) (stride a s m) j =
      scaled a (((m : ℤ) + j) * (skip a s m : ℤ)) := by
  simp [node, stride, scaled, add_mul, mul_assoc]

theorem node_grid (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hj : j ≤ m) :
    node 0 (stride a s m) j ∈ Grid a s := by
  obtain ⟨hd, _, hu⟩ := stride_bounds hm h
  refine ⟨by rw [centered_node, index_scaled], ?_⟩
  simp only [node, zero_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * stride a s m)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ m) hd.le).trans hu

theorem shifted_node_bounds (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) (hj : j ≤ m) :
    ∃ p : ℤ, node (m * stride a s m) (stride a s m) j = scaled a p ∧
      (p : ℝ) * a.val ∈ Set.Icc (s / 2) (2 * s) := by
  obtain ⟨hd, hl, hu⟩ := stride_bounds hm h
  refine ⟨_, shifted_node a s m j, ?_⟩
  push_cast
  rw [mul_assoc]
  change ((m : ℝ) + j) * stride a s m ∈ _
  rw [Set.mem_Icc, add_mul]
  have hj' := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) ≤ m) hd.le
  exact ⟨hl.trans (le_add_of_nonneg_right (by positivity)), by linarith only [hu, hj']⟩

/-- Uniform cost per degree in each variable. -/
def cost : ℝ := 2 * 4 * Real.exp 1

theorem one_le_cost : 1 ≤ cost := by
  unfold cost
  linarith [Real.add_one_le_exp 1]

theorem weights_le (hm : 0 < m) (h : (m : ℝ) * a.val ≤ s) {u : ℝ} {z : ℂ}
    (hn : ∀ j ≤ m, ‖z - node u (stride a s m) j‖ ≤ 2 * s) :
    (∑ j ∈ range (m + 1), ‖weight m u (stride a s m) z j‖) ≤ cost ^ m := by
  obtain ⟨hd, hl, _⟩ := stride_bounds hm h
  exact sum_weight_bound (by norm_num : (0 : ℝ) ≤ 4) hd fun j hj =>
    (hn j hj).trans (by linarith only [hl])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end

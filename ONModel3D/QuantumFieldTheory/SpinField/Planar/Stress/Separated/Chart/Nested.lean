module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Translation

/-!
# Two nested cuts give one ordinary coordinate

For a configuration without tied projections, the weak and strict
high sides differ by one label. Their opposite displacements realize a
single-site shift. This uses redundant coordinates and does not require
choosing a sorting permutation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology


variable {n : ℕ} {y : Config 2 n} {a : Spacing} {s : ℝ}

/-- The two nested suffixes, with the boundary point included or excluded. -/
abbrev Side (n : ℕ) := Coord n × Bool

def highSide (y : Config 2 n) (p : Side n) : Finset (Fin n) :=
  univ.filter fun i => if p.2 then y p.1.1 p.1.2 ≤ y i p.1.2 else y p.1.1 p.1.2 < y i p.1.2

def sideDirection (y : Config 2 n) (p : Side n) : Fin n → Site :=
  direction (.axis p.1.2) (highSide y p)

theorem highSide_gap (y : Config 2 n) (p : Side n) :
    Wick.gap (.axis p.1.2) (highSide y p) y := by
  intro i hi j hj
  rcases p with ⟨⟨k, d⟩, b⟩
  cases b <;> simp [highSide, Wick.Normal.level] at hi hj ⊢
  · exact hi.trans_lt hj
  · exact hi.trans_le hj

theorem sideDirection_sub (hy : Wick.Untied y) (p : Coord n) :
    sideDirection y (p, true) - sideDirection y (p, false) =
      Pi.single p.1 (Pi.single p.2 1) := by
  funext i
  by_cases h : i = p.1
  · subst i
    simp [sideDirection, highSide, direction, latticeNormal]
  have hn : y i p.2 ≠ y p.1 p.2 := (hy p.2).ne h
  have hh : i ∈ highSide y (p, true) ↔ i ∈ highSide y (p, false) := by
    simp only [highSide, mem_filter, mem_univ, true_and, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨fun h => lt_of_le_of_ne h hn.symm, fun h => h.le⟩
  simp only [sideDirection, direction, Pi.sub_apply, hh, sub_self, Pi.single_eq_of_ne h]

/-- A complex displacement and its opposite on the two high sides. -/
def opposite (z : Coord n → ℂ) (p : Side n) : ℂ :=
  if p.2 then z p.1 else -z p.1

theorem opposite_differentiable (n : ℕ) : Differentiable ℂ (opposite (n := n)) := by
  apply differentiable_pi.mpr
  rintro ⟨p, b⟩
  have hd : Differentiable ℂ (fun z : Coord n → ℂ => z p) := differentiable_apply _
  cases b
  · exact hd.neg
  · exact hd

theorem opposite_norm (z : Coord n → ℂ) (p : Side n) : ‖opposite z p‖ = ‖z p.1‖ := by
  rcases p with ⟨p, b⟩
  cases b <;> simp [opposite]

theorem scaled_neg (a : Spacing) (p : ℤ) : scaled a (-p) = -scaled a p := by
  simp [scaled]

theorem index_neg {z : ℂ} (hz : z ∈ Grid a s) : index a (-z) = -index a z := by
  have h := index_scaled a (-index a z)
  rwa [scaled_neg, hz.1] at h

theorem opposite_grid {z : Coord n → ℂ} (hz : ∀ p, z p ∈ Grid a s) (p : Side n) :
    opposite z p ∈ Grid a s := by
  rcases p with ⟨p, b⟩
  cases b
  · change -z p ∈ Grid a s
    exact ⟨by rw [index_neg (hz p), scaled_neg, (hz p).1], by rw [norm_neg]; exact (hz p).2⟩
  · exact hz p

/-- Opposite shifts in the two nested cuts cancel on every other label. -/
theorem translate_opposite (hy : Wick.Untied y) {z : Coord n → ℂ}
    (hz : ∀ p, z p ∈ Grid a s) :
    translate a (sideDirection y) (opposite z) = displacement a z := by
  rw [translate, Fintype.sum_prod_type]
  have ht (p : Coord n) :
      (∑ b : Bool, index a (opposite z (p, b)) • sideDirection y (p, b)) =
        index a (z p) • Pi.single p.1 (Pi.single p.2 (1 : ℤ)) := by
    rw [Fintype.sum_bool]
    change index a (z p) • _ + index a (-z p) • _ = _
    rw [index_neg (hz p), neg_smul, ← sub_eq_add_neg, ← smul_sub, sideDirection_sub hy]
  simp only [ht]
  funext i d
  rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single (i, d)]
  · simp [displacement]
  · rintro ⟨j, e⟩ _ h
    by_cases hi : i = j
    · subst j
      have hd : d ≠ e := by rintro rfl; exact h rfl
      simp [hd]
    simp [hi]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.LocalCut

/-!
# A whole interval of displacements that remove a coordinate tie

The finite set of equal projections is as in
`OrderedPhase.Wick.Untie`. Here we retain the conclusion uniformly
over all sufficiently small positive displacements of a fixed cut.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology


variable {n : ℕ} {y : Config 2 n}

/-- Track all projection equalities, including the fixed diagonal triples. -/
def ties (y : Config 2 n) : Finset (Fin 3 × Fin n × Fin n) :=
  univ.filter fun p => y p.2.1 p.1 = y p.2.2 p.1

@[simp] theorem mem_ties (y : Config 2 n) (d : Fin 3) (i j : Fin n) :
    (d, i, j) ∈ ties y ↔ y i d = y j d := by simp [ties]

theorem ties_subset_injective (hy : Injective y) {z : Config 2 n} (hz : ties z ⊆ ties y) :
    Injective z := by
  intro i j h
  exact hy (funext fun d => (mem_ties y d i j).mp (hz ((mem_ties z d i j).mpr (congrFun h d))))

private theorem ties_near (y : Config 2 n) : ∀ᶠ z in 𝓝 y, ties z ⊆ ties y := by
  have he : ∀ᶠ z in 𝓝 y, ∀ (i j : Fin n) (d : Fin 3), y i d ≠ y j d → z i d ≠ z j d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun d => eventually_all.mpr fun h => ?_
    exact (isOpen_ne_fun ((continuous_apply d).comp (continuous_apply i))
      ((continuous_apply d).comp (continuous_apply j))).mem_nhds h
  filter_upwards [he] with z hz
  rintro ⟨d, i, j⟩ h
  exact (mem_ties y d i j).mpr (of_not_not fun hne => hz i j d hne ((mem_ties z d i j).mp h))

private theorem untie_diagonal {d e : Fin 3} {i j : Fin n}
    (hd : y i d = y j d) (he : y i e < y j e) :
    ∃ w S, Wick.gap w S y ∧ ∃ b : ℝ, 0 < b ∧
      ∀ t ∈ Set.Ioc 0 b, ties (Wick.move w S t y) ⊂ ties y := by
  have hde : d ≠ e := by rintro rfl; exact he.ne hd
  let w := Wick.Normal.diagonal d e hde
  let S := univ.filter fun l => w.level (y i) < w.level (y l)
  have hS (l : Fin n) : l ∈ S ↔ w.level (y i) < w.level (y l) := by simp [S]
  have hi : i ∉ S := by simp [hS]
  have hj : j ∈ S := (hS j).mpr (by simp [w, Wick.Normal.level, hd, he])

  have hg : Wick.gap w S y := by
    exact fun k hk l hl => (le_of_not_gt (mt (hS k).mpr hk)).trans_lt ((hS l).mp hl)
  have hlim : Tendsto (fun t => Wick.move w S t y) (𝓝 0) (𝓝 y) := by
    simpa only [Wick.move_zero] using (Wick.continuous_move_time w S y).tendsto 0
  obtain ⟨b, hb, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hlim.eventually (ties_near y))
  refine ⟨w, S, hg, b, hb, ?_⟩
  rintro t ⟨ht, ht'⟩
  have hs : ties (Wick.move w S t y) ⊆ ties y := hsub (a := t)
    (by rwa [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht])
  refine (ssubset_iff_of_subset hs).mpr ⟨(d, i, j), (mem_ties _ _ _ _).mpr hd, ?_⟩
  rw [mem_ties]
  simp [Wick.move, hi, hj, w, Wick.Normal.vector, hde, hd, ht.ne']

theorem untie_interval (hy : Injective y) (hu : ¬ Wick.Untied y) :
    ∃ w S, Wick.gap w S y ∧ ∃ b : ℝ, 0 < b ∧
      ∀ t ∈ Set.Ioc 0 b, ties (Wick.move w S t y) ⊂ ties y := by
  obtain ⟨d, hd⟩ := not_forall.mp hu
  obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hd
  obtain ⟨e, he⟩ := Function.ne_iff.mp (hy.ne hne)
  rcases lt_or_gt_of_ne he with h | h
  · exact untie_diagonal hij h
  · exact untie_diagonal hij.symm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end

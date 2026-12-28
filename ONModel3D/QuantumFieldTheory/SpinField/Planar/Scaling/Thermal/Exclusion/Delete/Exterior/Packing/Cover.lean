module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Increment

/-! A single majorant controls all centers. Inserting a point adds
one bump, even when several old radii decrease at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open scoped Classical

variable {E : Type*} [MetricSpace E] {S : Finset E} {x y z : E} {c : ℝ} {f : E → ℝ}

structure Covers (S : Finset E) (f : E → ℝ) : Prop where
  base : ∀ z, 1 ≤ f z
  point : ∀ x ∈ S, ∀ z, weight (max (radius S x) (dist x z)) ≤ f z

theorem Covers.price (h : Covers S f) (hc : 0 < c) (hu : c ≤ 1)
    (hy : Admits c S y) :
    weight (gap S y) ≤ (c⁻¹)^3 * f y := by
  have hr := gap_pos (hy.new hc)
  have hh : weight (gap S y / c) ≤ f y := by
    rcases gap_cases S y with he | ⟨x,hx,he⟩
    · have h₁ : 1 ≤ gap S y / c := (le_div_iff₀ hc).mpr (by simpa [he] using hu)
      exact (weight_anti one_pos h₁).trans (by simpa [weight] using h.base y)
    have h₂ : max (radius S x) (dist x y) ≤ gap S y / c := by
      refine max_le ((le_div_iff₀' hc).mpr ((hy _ hx).trans_eq he)) ?_
      rw [dist_comm,he]
      exact (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hr.le hu)
    exact (weight_anti (lt_max_of_lt_left (radius_pos _ _)) h₂).trans (h.point _ hx _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by unfold weight; field_simp)

theorem Covers.initial (h : Covers S f) (hc : 0 < c) (hu : c ≤ 1)
    (hy : Admits c S y) (z : E) :
    weight (max (gap S y) (dist y z)) ≤ f z + bump c (gap S y) (dist y z) := by
  have hr := gap_pos (hy.new hc)
  rcases gap_cases S y with he | ⟨x,hx,he⟩
  · have h₁ : 1 ≤ max (gap S y) (dist y z) := he.symm.trans_le (le_max_left ..)
    exact (weight_anti one_pos h₁).trans
      ((show weight 1 ≤ f z by simpa [weight] using h.base z).trans
        (le_add_of_nonneg_right (bump_nonneg hc hr dist_nonneg)))
  have hr' : gap S y ≤ gap S y / c := (le_div_iff₀ hc).mpr
    (mul_le_of_le_one_right hr.le hu)
  refine (increment (b := max (radius S x) (dist x z)) hc hr dist_nonneg (lt_max_of_lt_left hr)
    (lt_max_of_lt_left (radius_pos S x)) ?_ ?_).trans
      (add_le_add (h.point x hx z) le_rfl)
  · refine max_le (((le_div_iff₀' hc).mpr ((hy _ hx).trans_eq he)).trans
      (le_add_of_nonneg_left (lt_max_of_lt_left hr).le)) ?_
    have hh := dist_triangle x y z
    rw [dist_comm x y,he] at hh
    exact hh.trans (by linarith only [hr',le_max_right (gap S y) (dist y z)])
  linarith only [hr,le_max_right (gap S y) (dist y z),le_max_left (gap S y) (dist y z)]

private theorem shift (hc : 0 < c) (hu : c ≤ 1) (hy : Admits c S y) (hx : x ∈ S) :
    radius S x ≤ dist y x + gap S y / c := by
  have hr := gap_pos (hy.new hc)
  have hr' : gap S y ≤ gap S y / c := (le_div_iff₀ hc).mpr
    (mul_le_of_le_one_right hr.le hu)
  rcases gap_cases S y with he | ⟨z,hz,he⟩
  · exact (gap_le_one _ _).trans (by linarith only [hr',he,dist_nonneg (x := y) (y := x)])
  by_cases hxz : z = x
  · subst z
    exact ((le_div_iff₀' hc).mpr ((hy _ hx).trans_eq he)).trans
      (le_add_of_nonneg_left dist_nonneg)
  refine (radius_le hz hxz).trans ((dist_triangle x y z).trans ?_)
  rw [dist_comm x y,he]
  exact add_le_add le_rfl hr'

theorem Covers.insert (h : Covers S f) (hc : 0 < c) (hu : c ≤ 1)
    (hy : Admits c S y) :
    Covers (insert y S) (fun z => f z + bump c (gap S y) (dist y z)) := by
  have hr := gap_pos (hy.new hc)
  have hb (z) := bump_nonneg (t := dist y z) hc hr dist_nonneg
  refine ⟨fun z => (h.base z).trans (le_add_of_nonneg_right (hb z)),?_⟩
  intro x hx z
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [radius_new (hy.new hc)]
    exact h.initial hc hu hy z
  have he : x ≠ y := fun hh => hy.new hc (hh ▸ hx)
  rw [radius_insert he]
  rcases le_total (radius S x) (dist y x) with h₁ | h₁
  · rw [min_eq_left h₁]
    exact (h.point x hx z).trans (le_add_of_nonneg_right (hb z))
  rw [min_eq_right h₁]
  have hg := gap_le y hx
  have h₂ := le_max_left (dist y x) (dist x z)
  have h₃ := le_max_right (dist y x) (dist x z)
  refine (increment (b := max (radius S x) (dist x z)) hc hr dist_nonneg
    ((hr.trans_le hg).trans_le h₂) (lt_max_of_lt_left (radius_pos S x)) ?_ ?_).trans
    (add_le_add (h.point x hx z) le_rfl)
  · exact max_le ((shift hc hu hy hx).trans (add_le_add h₂ le_rfl))
      (h₃.trans (le_add_of_nonneg_right (by positivity)))
  linarith only [hg,h₂,h₃,dist_triangle y x z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

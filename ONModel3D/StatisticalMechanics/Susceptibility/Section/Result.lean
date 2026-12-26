module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Compare

/-! Infinite-width pressure after the time limit, as in density-energy (5)–(6).
The comparison through common multiples gives convergence along all widths
and an explicit error bound even for a one-site section. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open Filter Pressure
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem tendsto_error (β : ℝ) :
    Tendsto (fun m : ℕ => 4 * β / ((m+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem cauchy (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    CauchySeq (fun m : ℕ => sectionLog β hij h t (m+1)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨d,hd⟩ := eventually_atTop.mp ((tendsto_error β).eventually_lt_const (half_pos hε))
  refine ⟨d, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  exact (compare hβ hij h t (m+1) (n+1)).trans_lt
    ((add_lt_add (hd m hm) (hd n hn)).trans_eq (add_halves ε))

/-- Convergence of the pressure per section site for all real fields and tilts. -/
theorem tendsto (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun m : ℕ => sectionLog β hij h t (m+1)) atTop (𝓝 (bulk β hij h t)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchy hβ hij h t)
  rwa [bulk, hx.limUnder_eq]

theorem tendsto_gain (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun m : ℕ => sectionLog β hij h t (m+1) - sectionLog β hij h 0 (m+1))
      atTop (𝓝 (gain β hij h t)) :=
  (tendsto hβ hij h t).sub (tendsto hβ hij h 0)

/-- The seam estimate persists in the infinite-width limit. -/
theorem abs_sub_bulk_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] :
    |sectionLog β hij h t M - bulk β hij h t| ≤ 4 * β / (M : ℝ) := by
  have hu := (tendsto_error β).const_add (4 * β / (M : ℝ))
  rw [add_zero] at hu
  exact le_of_tendsto_of_tendsto' ((tendsto hβ hij h t).const_sub _).abs hu
    (fun m => compare hβ hij h t M (m+1))

/-- In particular this applies to cofinal widths divisible by a prescribed
period, without any change in the limiting pressure. -/
theorem tendsto_along (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ)
    {I : Type*} {l : Filter I} {M : I → ℕ} [∀ a, NeZero (M a)] (hM : Tendsto M l atTop) :
    Tendsto (fun a => sectionLog β hij h t (M a)) l (𝓝 (bulk β hij h t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun a => by rw [Real.dist_eq]; exact abs_sub_bulk_le hβ hij h t (M a))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM))

/-- The widths in the prism formulation start at three. -/
theorem tendsto_prism (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    Tendsto (fun m : ℕ => sectionLog β hij h t (m+3) - sectionLog β hij h 0 (m+3))
      atTop (𝓝 (gain β hij h t)) :=
  (tendsto_gain hβ hij h t).comp (tendsto_add_atTop_nat 2)

theorem one_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) :
    sectionLog β hij h t 1 - 4 * β ≤ bulk β hij h t := by
  have hc := (abs_le.mp (abs_sub_bulk_le hβ hij h t 1)).2
  rw [Nat.cast_one, div_one] at hc
  linarith only [hc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

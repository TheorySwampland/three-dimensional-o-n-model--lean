module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Instance

/-! The increments of the marked potential on thin slabs, uniformly in the position
of the slab, continuity/scalar-variance/slice.md (8).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {π : SpinConfiguration N → Site → Site} {D : LatticeBond → SpinConfiguration N → ℝ}

theorem box_mono {n l : ℕ} (h : n ≤ l) : box n ⊆ box l := fun x hx => by
  rw [Pressure.box_mem_iff] at hx ⊢
  intro i
  have := hx i
  omega

theorem slab_mono (M R : ℕ) (d : Fin 3) (s r : ℝ) : slab (M * R) d s r ⊆ slab ((M + 1) * R) d s r :=
  Finset.filter_subset_filter _ (box_mono (Nat.mul_le_mul_right R M.le_succ))

/-- The parameter of the displacement estimates. -/
theorem root_bounds {κ : ℝ} (h : 0 < κ) (h1 : κ ≤ 1) :
    0 < κ ^ ((1:ℝ)/8) ∧ κ ^ ((1:ℝ)/8) ≤ 1 ∧ (κ ^ ((1:ℝ)/8)) ^ 8 = κ := by
  refine ⟨Real.rpow_pos_of_pos h _, Real.rpow_le_one h.le h1 (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num

theorem sqrt_root {κ : ℝ} (h : 0 < κ) : √(κ ^ ((1:ℝ)/8)) = κ ^ ((1:ℝ)/16) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h.le]
  norm_num

theorem sqrt_sqrt_root {κ : ℝ} (h : 0 < κ) : √(√(κ ^ ((1:ℝ)/8))) = κ ^ ((1:ℝ)/32) := by
  rw [sqrt_root h, Real.sqrt_eq_rpow, ← Real.rpow_mul h.le]
  norm_num

/-- In a thin slab the potential changes little under small displacements. -/
theorem slabTrace (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (ht : LowerTail β E ν)
    (hr : Represents β E ν π D) : SlabTrace β E ν := by
  intro L M q hq
  obtain ⟨m₂, b, B, G, hF⟩ := hr.frame hβ ht
  obtain ⟨m, C, hU⟩ := exists_rough hm he L
  obtain ⟨K, hK, hs⟩ := hF.exists_thin_power m C (M := M + 1) (by omega) hq
  refine ⟨K, hK, fun ε κ hε hε1 hκ hκ1 => ?_⟩
  obtain ⟨h0, h1, h8⟩ := root_bounds hκ hκ1
  filter_upwards [hs ε _ hε hε1 h0 h1, eventually_ge_atTop 1] with R hR hR1 Q g hg d s k hk
  rw [div_le_iff₀ (by positivity), ← sqrt_root hκ]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (slab_mono M R d s _) fun x _ _ =>
    integral_nonneg fun σ => pow_nonneg (abs_nonneg _) q).trans ?_
  exact hR _ (hU R hR1 Q g hg) k (by rwa [h8]) d s

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end

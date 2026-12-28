module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.BandWeight

/-! The band comparison is made at a fixed stress center. Its bound does
not depend on that center or on the finite set on which the exterior
polynomial is evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {W : Part → Width}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

theorem band_response_small (hν : HasPositiveSpinMoments ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hsep : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (ha : Vanishing a) (he : ExteriorComparison ν Δ B z D a W n)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (j : ℕ) (l : Fin n → Fin 2)
    (t : Fin 3 × Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ k in atTop, ∀ x Y,
      |response ν Δ B z D (a k) k W l t x Y (bandCoefficient (a k) f l j r x)| < ε := by
  choose g hg hg' using fun i => component_majorant (hf i) (l i)
  have hgn (i x) : 0 ≤ g i x := (abs_nonneg _).trans (hg' i x)
  obtain ⟨C, hC, hcomp⟩ := he j l t
  let u : Fin n → Fin 2 := fun _ => 0
  have ht := magnetic_band hS h hsep hk ha (Fin.append u u) (append_compact hg)
    (ε^2 / C) (by positivity)
  filter_upwards [ht] with r hr
  filter_upwards [hr, hcomp] with k hm hc x Y
  have hs := polynomial_square_le (Y := Y) hν z u r hg hgn
    (fun y _ => band_coefficient_le (a k) hg' j r x y)
  have hq := hc x Y _ (band_outside (a k) f l j r x Y)
  apply abs_lt_of_sq_lt_sq _ hε.le
  exact (hq.trans (mul_le_mul_of_nonneg_left hs hC.le)).trans_lt
    ((lt_div_iff₀' hC).mp ((le_abs_self _).trans_lt hm))

/-- Any partial sum of one absolute component of the tensor test has a
common mass bound, along the entire mesh. -/
theorem tensor_mass_bound (ha : Vanishing a) (hA : IsWindow A) (t : Fin 3 × Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (X : Finset Site),
      ∑ x ∈ X, (a k).val ^ 3 * |A (position (a k) x) t.1 t.2 / 2| ≤ C := by
  let F (p : Point 2) := |A p t.1 t.2 / 2|
  have hc : Continuous F := ((hA.continuous_entry t.1 t.2).div_const 2).abs
  have hf : HasCompactSupport F :=
    hA.1.comp_left (g := fun P : Tensor => |P t.1 t.2 / 2|) (by simp)
  let H : Config 2 1 → ℝ := fun v => F (v 0)
  have hH : HasCompactSupport H := hf.comp_homeomorph (Homeomorph.funUnique (Fin 1) (Point 2))
  have ht : Tendsto (fun k => ∑' x : Site, (a k).val ^ 3 * F (position (a k) x))
      atTop (𝓝 (∫ y, H y)) := by
    refine (tendsto_sample ha (hc.comp (continuous_apply 0)) hH).congr fun k => ?_
    exact (Equiv.funUnique (Fin 1) Site).tsum_eq (fun x => (a k).val ^ 3 * F (position (a k) x))
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨|C| + 1, by positivity, fun k X => ?_⟩
  have hs : Summable (fun x : Site => (a k).val ^ 3 * F (position (a k) x)) := by
    classical
    refine summable_of_ne_finset_zero (s := (finite_position_support (a k) hf).toFinset)
      fun x hx => ?_
    have hz : F (position (a k) x) = 0 := by
      by_contra hn
      exact hx ((finite_position_support _ hf).mem_toFinset.mpr hn)
    rw [hz, mul_zero]
  exact (hs.sum_le_tsum X (fun _ _ => mul_nonneg (pow_nonneg (a k).property.le _)
    (abs_nonneg _))).trans ((hC (Set.mem_range_self k)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

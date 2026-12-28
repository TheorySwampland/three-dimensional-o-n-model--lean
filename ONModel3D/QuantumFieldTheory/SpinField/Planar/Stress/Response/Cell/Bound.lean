module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Limit

/-!
# Uniform size of a moving cell test

The two averaged magnetic windows stay in fixed disjoint neighborhoods.
Their lattice weights have bounded total mass, even though the test
itself depends on the mesh. This yields a finite-scale prediction
estimate with the same wall for both cubic components.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell.Buffer

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation ContactGrid NonGaussian
open scoped Topology

variable {u : Test} (d : Cell.Buffer u)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

private def mass (p : Part) (l : Colors) (t : Index) (n : ℕ) : ℝ :=
  ∑' x : Sites, (mesh n).val ^ (3 * 3) * ‖test (d.family n) p l t (position (mesh n) ∘ x)‖

private theorem mass_tendsto (p : Part) (l : Colors) (t : Index) :
    Tendsto (d.mass p l t) atTop (𝓝 (∫ y, ‖test u p l t y‖)) := by
  let F (r : ℝ) (y : Config 2 3) := ‖test (d.sample r) p l t y‖
  have hs (r : ℝ) : tsupport (F r) ⊆ d.triple p := by
    refine Set.Subset.trans (closure_mono ?_) (d.test_support r p l t)
    exact fun x hx h => hx (by simp only [F, h, norm_zero])
  have hb : IsBoundedUnder (· ≤ ·) (meshFilter mesh (d.triple p))
      (norm ∘ fun _ : ℕ × Sites => (1 : ℝ)) :=
    isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ => by simp)
  have he := tendsto_grid_delta (F := F) (X := fun _ _ => 1)
    mesh_vanishing (d.triple_compact p) (d.continuous_test p l t).norm hs hb
  have ht := tendsto_sample mesh_vanishing (test_continuous u p l t).norm
    (test_compact u p l t).norm
  unfold mass family
  simpa only [gridSum, F, mul_one, d.sample_zero, sub_add_cancel, zero_add]
    using he.add ht

/-- The constant is independent of the observable, lattice law and
magnetic normalization. The bound on the word is only required on
the physical support of the cell detector. -/
theorem measured_bound (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}
      {z : Spacing → Spacing} {X : Observable} {n : ℕ} {E : ℝ},
      IsFreeBoundaryState betaChi ν → Integrable X ν.toMeasure → 0 ≤ E →
      (∀ x : Sites, position (mesh n) ∘ x ∈ d.triple p →
        ∀ k l, |wordAt ν z (mesh n) l (orientation X k) x| ≤ E) →
      |measured ν z n (d.family n) p X| ≤ C * E := by
  let A (t : Index) := ∑ k, |orbitWeight (Insertion.pair t) p k|
  have he := tendsto_finsetSum (Finset.univ : Finset Colors) fun l _ =>
    tendsto_finsetSum (Finset.univ : Finset Index) fun t _ =>
      (d.mass_tendsto p l t).mul_const (A t)
  obtain ⟨C,hC⟩ := he.bddAbove_range
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro ν z X n E hν hi hE hx
  have hc := (hC (Set.mem_range_self n)).trans ((le_abs_self C).trans (le_add_of_nonneg_right
    zero_le_one))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hE)
  unfold measured
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  let Y := wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p X)
  have hy (x : Sites) (h : position (mesh n) ∘ x ∈ tsupport (test (d.family n) p l t)) :
      |Y x - 0| ≤ A t * E := by
    rw [sub_zero, show Y x = _ from wordAt_orbit hν hi z (mesh n) l p (Insertion.pair t) x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold A
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx x (d.test_support _ p l t h) k l) (abs_nonneg _)
  have ht := gridSum_error (X := Y) (Y := fun _ => 0) (mesh n)
    (test_compact (d.family n) p l t) hy
  have hz : gridSum (mesh n) (test (d.family n) p l t) (fun _ => 0) = 0 := by simp [gridSum]
  rw [hz, sub_zero, Real.norm_eq_abs, ← mul_assoc] at ht
  exact ht

/-- Fix a single wall radius before choosing either projected observable. -/
theorem threeBox_bound (hν : IsFreeBoundaryState betaChi ν) (h : ThreeBox ν z) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p X, IntegrableProbe p X →
      DependsOn X (box (⌊ρ * n⌋₊ - 1) : Set Site) →
      |measured ν z n (d.family n) p X| ≤ C * prediction X ⌊ρ * n⌋₊ := by
  have hi : ∀ y ∈ d.triple .diagonal ∪ d.triple .shear, Function.Injective y :=
    fun y hy => hy.elim (d.triple_injective _ y) (d.triple_injective _ y)
  obtain ⟨ρ,hρ,C,hC,hbox⟩ := h _ ((d.triple_compact .diagonal).union
    (d.triple_compact .shear)) hi
  obtain ⟨D,hD,hd⟩ := d.measured_bound .diagonal
  obtain ⟨F,hF,hf⟩ := d.measured_bound .shear
  refine ⟨ρ,(D + F) * C,hρ,by positivity,?_⟩
  filter_upwards [hbox] with n hn p X hX hs
  rw [mul_assoc]
  have he := mul_nonneg hC.le (prediction_nonneg X ⌊ρ * n⌋₊)
  cases p with
  | diagonal =>
    refine le_trans (hd hν (hX.integrable_state hν) he ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) he)
    exact fun x hx => hn x (Or.inl hx) _ X hX hs
  | shear =>
    refine le_trans (hf hν (hX.integrable_state hν) he ?_)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) he)
    exact fun x hx => hn x (Or.inr hx) _ X hX hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell.Buffer
end

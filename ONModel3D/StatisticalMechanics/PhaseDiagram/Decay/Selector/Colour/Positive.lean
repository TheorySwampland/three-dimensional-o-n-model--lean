module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Cauchy

/-! Reflection positivity for a magnetic square represented by pairs of
ordinary windows. All limits are taken with the finite set of marks and the
windows held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark (Masses Converges)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D b n m g : ℕ} {h : Threshold.BoundaryState β ν}
  {M : Masses} {A : Filter (ℕ × ℕ)} [NeBot A] {α t : ℝ} (E : Frame N)
  {f f' F F' k k' : Fin m → Space → ℝ} {w : Fin n → Word}

theorem test_meet (hij : i ≠ j) (hA : A ≤ State.lattice) (hm : Converges h i j D A M)
    (hC : Chain.Colour i j ν)
    (hα : Tendsto (fun r : ℕ × ℕ => Chain.coefficient i j ν r.1) A (𝓝 α))
    (a : Fin n → ℝ) (hw : ∀ l, Valid D b g (w l)) (ht : 0 ≤ t)
    (hf : ∀ l u, Matches D g (w l).place (f u) (f' u) (F u) (F' u)) (q : ℝ) :
    Tendsto (fun r : ℕ × ℕ => ∫ s, test E i j ν D r.1 g a w s *
      conj (magnetic E i j ν D r.1 1 t f f' s) ∂ν.toMeasure)
      A (𝓝 ((∑ l, a l * meet α M g ⟨m, fun u x => t * F u x, F', q⟩ (w l) : ℝ) : ℂ)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine (tendsto_finsetSum _ fun l _ =>
    (tendsto_meet E hij hA hm hC hα (hw l).cube (c := (w l).charge)
      (fun v => ((hw l).2 v).2) (hw l).1 ht (hf l) q).const_mul (a l : ℂ)).congr fun r => ?_
  simp only [conj_magnetic]
  exact (integral_test E a w (continuous_magnetic E _ _ _ _ _ _)).symm

omit [NeBot A] in
theorem test_norm (hA : A ≤ State.lattice) (hC : Chain.Colour i j ν)
    {v : Fin m → Fin m → ℝ} (hp : ∀ u l, Paired D (f u) (f' u) (k l) (k' l) (v u l))
    (hf : ∀ u x, f u (turn x) = k u x) (hf' : ∀ u x, f' u (turn x) = k' u x) (t : ℝ) :
    Tendsto (fun r : ℕ × ℕ => ∫ s, magnetic E i j ν D r.1 1 t f f' s *
      conj (magnetic E i j ν D r.1 1 t f f' (s ∘ flip)) ∂ν.toMeasure)
      A (𝓝 ((6 * t ^ 2 * ∑ u, ∑ l, v u l ^ 2 : ℝ) : ℂ)) := by
  simp only [flip_magnetic E _ _ _ _ _ _ _ hf hf']
  exact (tendsto_norm E hC hp t).comp (State.lattice_radius.mono_left hA)

omit [NeBot A] in
theorem re_limit {u : ℝ} {F : ℕ × ℕ → ℂ} (h : Tendsto F A (𝓝 (u : ℂ))) :
    Tendsto (fun r => (F r).re) A (𝓝 u) :=
  (Complex.continuous_re.tendsto _).comp h

include E in
theorem positive (hij : i ≠ j) (hA : A ≤ State.lattice) (hm : Converges h i j D A M)
    (hC : Chain.Colour i j ν)
    (hα : Tendsto (fun r : ℕ × ℕ => Chain.coefficient i j ν r.1) A (𝓝 α))
    (a : Fin n → ℝ) (hw : ∀ l, Valid D b g (w l)) (ht : 0 ≤ t)
    (hmatches : ∀ l u, Matches D g (w l).place (f u) (f' u) (F u) (F' u))
    {v : Fin m → Fin m → ℝ} (hp : ∀ u l, Paired D (f u) (f' u) (k l) (k' l) (v u l))
    (hf : ∀ u x, f u (turn x) = k u x) (hf' : ∀ u x, f' u (turn x) = k' u x)
    (hr : ∀ u, Right (f u)) (hr' : ∀ u, Right (f' u)) :
    let q := 6 * t ^ 2 * ∑ u, ∑ l, v u l ^ 2
    (∑ l, a l * meet α M g ⟨m, fun u x => t * F u x, F', q⟩ (w l)) ^ 2 ≤
      q * ∑ l, ∑ u, a l * a u * mirrored M g (w l) (w u) := by
  intro q
  rw [mul_comm q]
  refine le_of_tendsto_of_tendsto ((re_limit
    (test_meet E hij hA hm hC hα a hw ht hmatches q)).pow 2)
    ((re_limit (tendsto_test E hij hA hm a hw)).mul
      (re_limit (test_norm E hA hC hp hf hf' t))) ?_
  filter_upwards [(State.lattice_radius.mono_left hA).eventually (eventually_gt_atTop 0)] with r hR
  exact cauchy E h i j hR a hw t hr hr'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end

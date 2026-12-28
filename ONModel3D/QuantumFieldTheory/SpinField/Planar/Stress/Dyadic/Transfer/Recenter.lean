module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear

/-! Bounds for every possible root of a fixed finite Gaussian table.
A recentering does not move the spins or change any measured velocity.
The moment bound here is only used at fixed lattice parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I : Type} [Fintype I] {T : Table I} {ν : Law} {r : ℕ} {M : ℝ}

/-- Keep the absolute sensor readings when changing the origin. -/
def recenter (T : Table I) (j : I) : Table I :=
  { T with root := j, pos := fun i => T.pos i + -T.pos j }

omit [Fintype I] in
theorem recenter_included (T : Table I) (M : ℝ) (j : I) (n : ℕ) (i : Fin n → I) :
    Included (recenter T j) M n i ↔ Included {T with root := j} M n i := by
  simp only [Included, recenter, add_sub_add_right_eq_sub]

theorem chain_recenter (T : Table I) (ν : Law) (M : ℝ) (c : Part) (j : I)
    (y : I × Fin 2 → ℝ) (n : ℕ) :
    chain ν M c (recenter T j) y n = chain ν M c {T with root := j} y n := by
  classical
  have he (i : Fin n → I) : (recenter T j).pos ∘ i =
      (fun k => (T.pos ∘ i) k + -T.pos j) := rfl
  simp only [chain, recenter_included, he, Chain.weight_translate]
  rfl

theorem strain_recenter (T : Table I) (ν : Law) (M : ℝ) (c : Part) (j : I)
    (y : I × Fin 2 → ℝ) :
    strain ν M c (recenter T j) y = strain ν M c {T with root := j} y := by
  simp only [strain, chain_recenter]

private theorem eventually_controlled {X : Observable} (hX : IsBoundedObservable X) :
    ∀ᶠ B : ℝ in atTop, ∀ μ : Law, Posterior.Controlled μ 1 B X := by
  obtain ⟨K, hK⟩ := hX.2
  have he (σ) : X σ ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK σ) 2
  have hm : IsBoundedObservable (fun σ => Real.exp (1 * X σ ^ 2)) := by
    refine ⟨(measurable_const.mul (hX.1.pow_const 2)).exp, Real.exp (K ^ 2), fun σ => ?_⟩
    dsimp only
    rw [one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (he σ)
  filter_upwards [eventually_ge_atTop (K ^ 2), eventually_ge_atTop (Real.exp (K ^ 2))]
    with B h₁ h₂ μ
  refine ⟨hX.1, (bounded_sq hX).integrable μ, ?_, hm.integrable μ, ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono ((bounded_sq hX).integrable μ) (integrable_const B) (fun σ => (he σ).trans h₁)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (hm.integrable μ) (integrable_const B) (fun σ => by
      exact (Real.exp_le_exp.mpr (by rw [one_mul]; exact he σ)).trans h₂)

private theorem strain_integrable {a B : ℝ} (h : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (c : Part) (σ : SpinConfiguration 2) :
    Integrable (fun ξ => strain ν M c T (report T σ ξ)) (noise I) := by
  let x := fun u => T.signal u σ
  let W := fun ξ : I × Fin 2 → ℝ => (factor a B M I) ^ 2 *
    (1 + twelfth x + twelfth ξ)
  have hm : Measurable (fun ξ => strain ν M c T (report T σ ξ)) :=
    (h.measurable_strain M c).comp
      (Measurable.of_eval fun u => measurable_const.add (measurable_pi_apply u))
  have hi : Integrable W (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hs : MemLp (fun ξ => strain ν M c T (report T σ ξ)) 2 (noise I) := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (hi.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
        (.of_forall fun _ => sq_nonneg _) ?_)
    filter_upwards with ξ
    let _ : Nonempty I := ⟨T.root⟩
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (strain_bound h ha hB hM c _) 2).trans ?_
    rw [mul_pow, ← pow_mul]
    unfold W factor
    rw [mul_pow (_ * _ * _), ← pow_mul, mul_assoc (_ ^ 2) (_ ^ _)]
    exact mul_le_mul_of_nonneg_left (size_six x ξ) (sq_nonneg _)
  exact hs.integrable (by norm_num)

theorem all_roots_integrable (ν : Law) (c : Part) (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site)) (j : I) :
    (∀ σ, Integrable (fun ξ => strain ν M c {T with root := j} (report T σ ξ)) (noise I)) ∧
      Integrable (root ν M c {T with root := j}) ν.toMeasure := by
  have hsig := eventually_all.mpr fun u => eventually_controlled (hS u)
  have hvel := eventually_all.mpr fun i => eventually_all.mpr fun b =>
    eventually_all.mpr fun k => eventually_controlled (hV i b k)
  obtain ⟨B, hB, h₁, h₂⟩ := ((eventually_ge_atTop (1:ℝ)).and (hsig.and hvel)).exists
  have hR : Regular ν r 1 B (recenter T j) :=
    ⟨by simp [recenter], hs, fun μ _ u => h₁ u μ, fun i b k => h₂ i b k ν⟩
  constructor
  · intro σ
    simp_rw [← strain_recenter]
    exact strain_integrable hR one_pos hB hM c σ
  have he : root ν M c {T with root := j} = root ν M c (recenter T j) := by
    funext σ
    simp only [root, strain_recenter]
    rfl
  rw [he]
  exact ((hR.root_lp one_pos hB hM (p := 1) le_rfl (Or.inl rfl) c).1).integrable (by norm_num)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end

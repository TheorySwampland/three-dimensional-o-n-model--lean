module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-! The Ward variation of a vector-valued magnetic test. The test construction and
the support calculation follow the Schwartz differentiation in Ising III, Ward/Test,
with the same velocity on both real components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped ContDiff Topology

variable {v : Fin 3 → RealTest} {Δ : ℝ} {μ : FieldLaw 2} {T : Insertion}

/-- Coordinate differentiation on real Schwartz tests with values in `E`. -/
def wardPartial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3) :
    SchwartzMap (Point 2) E →L[ℝ] SchwartzMap (Point 2) E :=
  (SchwartzMap.evalCLM ℝ (Point 2) E (Pi.single i 1 : Point 2)).comp
    (SchwartzMap.fderivCLM ℝ (Point 2) E)

theorem wardPartial_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : SchwartzMap (Point 2) E) (x : Point 2) :
    wardPartial E i f x = fderiv ℝ f x (Pi.single i 1) := by
  rw [wardPartial, ContinuousLinearMap.comp_apply, SchwartzMap.evalCLM_apply_apply,
    SchwartzMap.fderivCLM_apply]

/-- The divergence is a real Schwartz test even before a support restriction. -/
def wardDivergence (v : Fin 3 → RealTest) : RealTest :=
  ∑ i, wardPartial ℝ i (v i)

theorem trace_strain (v : Fin 3 → RealTest) (x : Point 2) :
    (strain v x).trace = wardDivergence v x := by
  rw [wardDivergence, sum_apply]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, strain, Matrix.of_apply, wardPartial_apply]
  ring

theorem strain_symm (v : Fin 3 → RealTest) (x : Point 2) : (strain v x).IsSymm := by
  ext i j
  simp only [strain, Matrix.transpose_apply, Matrix.of_apply, add_comm]

theorem strain_zero_of_notMem (v : Fin 3 → RealTest) {x : Point 2}
    (hx : x ∉ ⋃ i, tsupport ⇑(v i)) : strain v x = 0 := by
  have h (i : Fin 3) : x ∉ tsupport ⇑(v i) := fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
  ext i j
  simp only [strain, Matrix.of_apply, fderiv_of_notMem_tsupport ℝ (h i),
    fderiv_of_notMem_tsupport ℝ (h j), zero_apply, add_zero, zero_div, Matrix.zero_apply]

theorem strain_isWindow (hv : ∀ i, HasCompactSupport ⇑(v i)) : IsWindow (strain v) := by
  refine ⟨?_, strain_symm v, fun i j => ?_⟩
  · have hc : IsCompact (⋃ i, tsupport ⇑(v i)) := isCompact_iUnion fun i => hv i
    exact HasCompactSupport.of_support_subset_isCompact hc fun {_} hx =>
      by_contra fun h => hx (strain_zero_of_notMem v h)
  · simp only [strain, Matrix.of_apply, ← wardPartial_apply]
    exact (((wardPartial ℝ i (v j)).smooth _).add
      ((wardPartial ℝ j (v i)).smooth _)).div_const 2

theorem wardDivergence_compact (hv : ∀ i, HasCompactSupport ⇑(v i)) :
    HasCompactSupport ⇑(wardDivergence v) := by
  apply HasCompactSupport.of_support_subset_isCompact (strain_isWindow hv).1
  intro x hx
  by_contra h
  exact hx (by rw [← trace_strain, image_eq_zero_of_notMem_tsupport h, Matrix.trace_zero])

/-- Infinitesimal test action for a primary of scalar dimension `Δ`. -/
def wardOperator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : ℝ) (v : Fin 3 → RealTest) :
    SchwartzMap (Point 2) E →L[ℝ] SchwartzMap (Point 2) E :=
  (Δ / 3 - 1) • SchwartzMap.smulLeftCLM E (wardDivergence v) -
    ∑ i, (SchwartzMap.smulLeftCLM E (v i)).comp (wardPartial E i)

/-- The directional derivative is the sum of the three coordinate terms. -/
theorem ward_directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Point 2 →L[ℝ] E) (u : Point 2) :
    ∑ i, u i • D (Pi.single i 1) = D u := by
  simp_rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [← map_sum, Finset.univ_sum_single]

theorem wardOperator_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : ℝ) (v : Fin 3 → RealTest) (f : SchwartzMap (Point 2) E) (x : Point 2) :
    wardOperator E Δ v f x =
      ((Δ / 3 - 1) * (strain v x).trace) • f x - fderiv ℝ f x (fun j => v j x) := by
  simp only [wardOperator, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (wardDivergence v).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
    wardPartial_apply, smul_smul, trace_strain]
  exact congrArg (_ - ·) (ward_directional (fderiv ℝ f x) (fun j => v j x))

theorem wardOperator_tsupport_subset {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : ℝ) (v : Fin 3 → RealTest) (f : SchwartzMap (Point 2) E) :
    tsupport ⇑(wardOperator E Δ v f) ⊆ tsupport ⇑f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  rw [wardOperator_apply, image_eq_zero_of_notMem_tsupport h,
    fderiv_of_notMem_tsupport ℝ h, zero_apply, smul_zero, sub_zero]

/-- The two-component magnetic test appearing in the distributional Ward identity. -/
abbrev wardTest (Δ : ℝ) (v : Fin 3 → RealTest) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  wardOperator (SpinSpace 2) Δ v

theorem wardTest_apply (Δ : ℝ) (v : Fin 3 → RealTest) (f : SpinTest 2) (x : Point 2) :
    wardTest Δ v f x =
      ((Δ / 3 - 1) * (strain v x).trace) • f x - fderiv ℝ f x (fun j => v j x) :=
  wardOperator_apply Δ v f x

theorem wardTest_tsupport_subset (Δ : ℝ) (v : Fin 3 → RealTest) (f : SpinTest 2) :
    tsupport ⇑(wardTest Δ v f) ⊆ tsupport ⇑f :=
  wardOperator_tsupport_subset Δ v f

theorem wardTest_compact (Δ : ℝ) (v : Fin 3 → RealTest) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(wardTest Δ v f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (wardTest_tsupport_subset Δ v f)

/-- The full magnetic response, including the divergence term. -/
def wardResponse (μ : FieldLaw 2) (Δ : ℝ) (v : Fin 3 → RealTest)
    {n : ℕ} (f : Fin n → SpinTest 2) : ℝ :=
  ∑ i, mixedMoment μ (Function.update f i (wardTest Δ v (f i)))

theorem ward_iff_response :
    Ward μ Δ T ↔ ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
        T n f (strain v) = wardResponse μ Δ v f := by
  constructor
  · intro h n f hf v hv
    obtain ⟨g, hg, ht⟩ := h n f hf v hv
    have he : g = fun i => wardTest Δ v (f i) :=
      funext fun i => SchwartzMap.ext fun x => (hg i x).trans (wardTest_apply _ _ _ _).symm
    subst g
    exact ht
  · intro h n f hf v hv
    exact ⟨fun i => wardTest Δ v (f i), fun i => wardTest_apply _ _ _, h n f hf v hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Pairing

/-!
# An antisymmetric pair of windows above the plane

The windows have compact support in the open upper half space. They
form an admissible exterior test, and its bound by local magnetic
functions is the radial norm of the pair seen from the reference cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Shear.Net.Pair (Far Supported)
open QFTInfra.Field.CorrelationFunction
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ ε : ℝ} {a : Spacing}
    {f g : RealTest}

/-- A window with compact support strictly above the plane. -/
def Above (f : RealTest) : Prop := HasCompactSupport ⇑f ∧ ∀ y ∈ tsupport ⇑f, 0 < y 0

theorem location_finite {A : Set (Point 2)} (hA : IsCompact A) (a : Spacing) :
    (location a ⁻¹' A).Finite := by
  have ha₀ : 0 < a.val := a.property
  obtain ⟨C, hC⟩ := hA.isBounded.exists_norm_le
  refine (box ⌈C / a.val⌉₊).finite_toSet.subset fun x h => ?_
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h₁ := (norm_le_pi_norm (location a x) i).trans (hC _ h)
  change |a.val * (x i : ℝ)| ≤ C at h₁
  rw [abs_mul, abs_of_pos ha₀, mul_comm, ← le_div_iff₀ ha₀] at h₁
  have h' := abs_le.mp (h₁.trans (Nat.le_ceil _))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

theorem component_support (i : Fin (2 : ℕ+)) (f : RealTest) :
    tsupport ⇑(componentTest (N := 2) i f) ⊆ tsupport ⇑f := by
  let g := fun a : ℝ => a • EuclideanSpace.single i (1 : ℝ)
  have hz : g 0 = 0 := zero_smul _ _
  exact tsupport_comp_subset hz f

/-- A smeared spin is a finite sum over the sites of its window. -/
theorem sampled_sum (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (i : Fin (2 : ℕ+))
    (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    sampled z S a σ (componentTest i f) = (z a).val *
      ∑ x ∈ (location_finite hf a).toFinset, (a.val ^ 3 * 1) *
        ⟪componentTest (N := 2) i f (fun k => a.val * (x k : ℝ)), (σ x).val⟫ := by
  have h := (hS a).2 σ (componentTest i f)
  have he := h.unique (hasSum_sum_of_ne_finset_zero (s := (location_finite hf a).toFinset)
    fun x hx => ?_)
  · change (z a).val • S a σ (componentTest i f) = _
    rw [he, smul_eq_mul]
  have hn : location a x ∉ tsupport ⇑f := fun hm => hx ((location_finite hf a).mem_toFinset.mpr hm)
  have h₀ : componentTest (N := 2) i f (fun k => a.val * (x k : ℝ)) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => hn (component_support i f hm)
  rw [h₀, inner_zero_left, mul_zero]

theorem sampled_continuous (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (i : Fin (2 : ℕ+))
    (hf : HasCompactSupport ⇑f) : Continuous fun σ => sampled z S a σ (componentTest i f) := by
  rw [funext (sampled_sum hS z a i hf)]
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
  exact continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))

theorem sampled_above (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (i : Fin (2 : ℕ+))
    (hf : HasCompactSupport ⇑f) : DependsOn (fun σ => sampled z S a σ (componentTest i f))
      (location a ⁻¹' tsupport ⇑f) := by
  intro σ τ h
  simp only [sampled_sum hS z a i hf]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x ((location_finite hf a).mem_toFinset.mp hx)]

theorem crossed_continuous (f g : RealTest) : Continuous (crossed f g) :=
  ((continuous_eval_const _).mul (continuous_eval_const _)).sub
    ((continuous_eval_const _).mul (continuous_eval_const _))

theorem pair_square (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (f g : RealTest) (i j : Fin (2 : ℕ+)) :
    ∃ B : ℝ, ∀ᶠ a : Spacing in atBot, (∫ σ, (sampled z S a σ (componentTest i f) *
      sampled z S a σ (componentTest j g)) ^ 2 ∂ν.toMeasure) ≤ B := by
  let F : Fin 4 → SpinTest 2 :=
    ![componentTest i f, componentTest j g, componentTest i f, componentTest j g]
  refine ⟨mixedMoment μ F + 1, ?_⟩
  filter_upwards [(hl.2 4 F).2.2.eventually_le_const (lt_add_one _)] with a h
  refine le_trans (le_of_eq ?_) h
  rw [mixedMoment, law_integral hS z a (Finset.measurable_fun_prod _ fun k _ =>
    (continuous_eval_const (F := Field 2) (F k)).measurable)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [F, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem crossed_upper (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (hf : Above f) (hg : Above g) : Upper ν S z (crossed f g) := by
  have hc (a : Spacing) : Continuous (crossed f g ∘ sampled z S a) :=
    ((sampled_continuous hS z a 0 hf.1).mul (sampled_continuous hS z a 1 hg.1)).sub
      ((sampled_continuous hS z a 1 hf.1).mul (sampled_continuous hS z a 0 hg.1))
  refine ⟨crossed_continuous f g, fun a => .of_continuous (hc a), fun a => ?_, ?_⟩
  · refine ⟨location a ⁻¹' tsupport ⇑f ∪ location a ⁻¹' tsupport ⇑g,
      (location_finite hf.1 a).union (location_finite hg.1 a), ?_, ?_⟩
    · intro x hx
      have h₀ : 0 < a.val * (x 0 : ℝ) := hx.elim (fun h => hf.2 _ h) fun h => hg.2 _ h
      have h₁ : (0 : ℝ) < x 0 := pos_of_mul_pos_right h₀ (le_of_lt a.property)
      have h₂ : 0 < x 0 := by exact_mod_cast h₁
      change 0 ≤ 2 * x 0
      omega
    · intro σ τ h
      have h₁ (i : Fin (2 : ℕ+)) := sampled_above hS z a i hf.1 fun x hx => h x (.inl hx)
      have h₂ (i : Fin (2 : ℕ+)) := sampled_above hS z a i hg.1 fun x hx => h x (.inr hx)
      simp only at h₁ h₂
      simp only [Function.comp_apply, crossed]
      rw [h₁ 0, h₁ 1, h₂ 0, h₂ 1]
  · obtain ⟨B₀, h₀⟩ := pair_square hS hl f g 0 1
    obtain ⟨B₁, h₁⟩ := pair_square hS hl f g 1 0
    refine ⟨2 * B₀ + 2 * B₁, ?_⟩
    filter_upwards [h₀, h₁] with a h₀ h₁
    have hi (i j : Fin (2 : ℕ+)) : Integrable (fun σ => (sampled z S a σ (componentTest i f) *
        sampled z S a σ (componentTest j g)) ^ 2) ν.toMeasure :=
      (((sampled_continuous hS z a i hf.1).mul (sampled_continuous hS z a j hg.1)).pow 2
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h := integral_mono (((hc a).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      (μ := ν.toMeasure)) (((hi 0 1).const_mul 2).add ((hi 1 0).const_mul 2)) fun σ => by
        change (sampled z S a σ (componentTest 0 f) * sampled z S a σ (componentTest 1 g) -
          sampled z S a σ (componentTest 1 f) * sampled z S a σ (componentTest 0 g)) ^ 2 ≤
          2 * (sampled z S a σ (componentTest 0 f) * sampled z S a σ (componentTest 1 g)) ^ 2 +
          2 * (sampled z S a σ (componentTest 1 f) * sampled z S a σ (componentTest 0 g)) ^ 2
        nlinarith [sq_nonneg (sampled z S a σ (componentTest 0 f) *
          sampled z S a σ (componentTest 1 g) +
          sampled z S a σ (componentTest 1 f) * sampled z S a σ (componentTest 0 g))]
    rw [integral_add' ((hi 0 1).const_mul 2) ((hi 1 0).const_mul 2), integral_const_mul,
      integral_const_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ zero_le_two)
      (mul_le_mul_of_nonneg_left h₁ zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end

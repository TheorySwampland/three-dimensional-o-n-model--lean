module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
public import MaximalCorrelation.Definition
public import NonzeroQFT.HankelSpectrum

/-! Two-point reflection forms on an arbitrary finite family of parallel
layers, as in infrared/scale.md. Site indices and weights need not be
distinct. All shifts of the Hankel matrix are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (ReflectionPositive IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {I : Type} [Fintype I]

theorem reflection_form_nonneg (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    {A : Set Site} {θ : Site → Site} (hr : ReflectionPositive ν.toMeasure A θ)
    (u : I → Site) (c : I → ℝ) (hu : ∀ i, u i ∈ A) :
    0 ≤ ∑ i, ∑ j, c i * c j * spinTwoPoint ν (u i - θ (u j)) := by
  let k : Fin N := ⟨0,N.pos⟩
  let X (σ : SpinConfiguration N) := ∑ i, c i * (σ (u i)).val k
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N x)
  have hX : Continuous X := continuous_finsetSum _ fun i _ => (hc _).const_mul _
  have hpos := hr (Set.range u) (Set.finite_range u) (Set.range_subset_iff.mpr hu) X
    ⟨hX.measurable,hX.memLp_of_hasCompactSupport (.of_compactSpace _), by
      intro σ τ he
      exact Finset.sum_congr rfl fun i _ => by rw [he (u i) (Set.mem_range_self i)]⟩
  let Y (i j : I) (σ : SpinConfiguration N) :=
    c i * c j * ((σ (θ (u j))).val k * (σ (u i)).val k)
  have hi (i j) : Integrable (Y i j) ν.toMeasure :=
    ((hc _).mul (hc _)).integrable_of_hasCompactSupport (.of_compactSpace _) |>.const_mul _
  have he (σ : SpinConfiguration N) : X σ * X (σ ∘ θ) = ∑ i, ∑ j, Y i j σ := by
    unfold X
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Y,Function.comp_apply]
    ring
  simp only [he] at hpos
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)⁻¹ by positivity)
  rw [zero_mul,← div_eq_mul_inv]
  refine hpos.trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Y
  rw [integral_const_mul,hs.coordinate_pair ht,mul_div_assoc]

/-- The transverse coefficients are real and arbitrary. -/
def layerCorrelation (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : Site) (u : I → Site) (c : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, c i * c j * spinTwoPoint ν (n • v + (u i - u j))

theorem layerCorrelation_bounded (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : Site) (u : I → Site) (c : I → ℝ) :
    ∃ C : ℝ, ∀ n, |layerCorrelation ν v u c n| ≤ C := by
  refine ⟨∑ i, ∑ j, |c i * c j|, fun n => ?_⟩
  unfold layerCorrelation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_spinTwoPoint_le_one _ _)

/-- At offset -n, reflect layer d to layer -(n+d). -/
theorem hankel_of_layers (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (v : Site) (u : I → Site) (c : I → ℝ)
    (hr : ∀ n : ℕ, ∃ (A : Set Site) (θ : Site → Site), ReflectionPositive ν.toMeasure A θ ∧
      (∀ i (d : ℕ), d • v + u i ∈ A) ∧
      ∀ i (d : ℕ), θ (d • v + u i) = u i - (n+d) • v) :
    HankelPositive (layerCorrelation ν v u c) := by
  intro J inst d b n
  obtain ⟨A,θ,hθ,hu,he⟩ := hr n
  have h := reflection_form_nonneg hs ht hθ (fun z : J × I => d z.1 • v + u z.2)
    (fun z => b z.1 * c z.2) (fun z => hu _ _)
  simp only [Fintype.sum_prod_type,he] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [layerCorrelation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hx : d i • v + u k - (u l - (n + d j) • v) =
      (n + d i + d j) • v + (u k - u l) := by
    simp only [add_smul]
    abel
  rw [hx]
  ring

theorem layer_measure {v : Site} {u : I → Site} {c : I → ℝ}
    (h : HankelPositive (layerCorrelation ν v u c)) :
    ∃ ρ : FiniteMeasure (Set.Icc (0:ℝ) 1),
      ∀ n : ℕ, (∫ t, (t : ℝ)^n ∂ρ.toMeasure) = layerCorrelation ν v u c n :=
  h.exists_hausdorff_measure (layerCorrelation_bounded ν v u c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

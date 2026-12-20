module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.BochnerBasic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
import MaximalCorrelation.Covariance

/-! The layer and frame argument of Critical.Layer, Direction, FrameReflection
and LayerMixing for a real one-site observable. Reflection positivity gives
the Hankel forms. Centering and mixing give decay, also in a magnetized law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory ProbabilityTheory Filter
open Critical
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (ReflectionPositive IsReflectionPositiveState IsLocalL2 translate axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {I : Type} [Fintype I]

theorem corr_tendsto_zero {A : C(Spin N,ℝ)} (hr : IsReflectionPositiveState ν.toMeasure)
    (ha : Normalized ν A) : Tendsto (corr ν A) cofinite (𝓝 0) := by
  let X (σ : SpinConfiguration N) := A (σ 0)
  have hc : Continuous X := A.continuous.comp (continuous_apply 0)
  have hx : IsLocalL2 ν.toMeasure {0} X :=
    ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun _ _ he => congrArg A (he 0 rfl)⟩
  have ht := hr.mixing _ _ (Set.finite_singleton 0) (Set.finite_singleton 0) X X hx hx
  refine ht.congr fun z => ?_
  have hm : (∫ σ, X σ ∂ν.toMeasure) = 0 := ha.mean
  rw [covariance_eq_sub hx.memLp (hx.memLp.comp_measurePreserving (hr.stationary z)),hm,
    zero_mul,sub_zero]
  simp only [X,Function.comp_apply,translate,add_zero,Pi.mul_apply,corr]

/-- The reflected form allows repeated sites and signed real coefficients. -/
theorem layer_form_nonneg (ht : IsTranslationInvariant ν) (A : C(Spin N,ℝ))
    {H : Set Site} {θ : Site → Site} (hr : ReflectionPositive ν.toMeasure H θ)
    (u : I → Site) (c : I → ℝ) (hu : ∀ i, u i ∈ H) :
    0 ≤ ∑ i, ∑ j, c i * c j * corr ν A (u i - θ (u j)) := by
  let X (σ : SpinConfiguration N) := ∑ i, c i * A (σ (u i))
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => A (σ x) :=
    A.continuous.comp (continuous_apply x)
  have hX : Continuous X := continuous_finsetSum _ fun i _ => (hc _).const_mul _
  have hpos := hr (Set.range u) (Set.finite_range u) (Set.range_subset_iff.mpr hu) X
    ⟨hX.measurable,hX.memLp_of_hasCompactSupport (.of_compactSpace _), by
      intro σ τ he
      exact Finset.sum_congr rfl fun i _ => by rw [he (u i) (Set.mem_range_self i)]⟩
  let Y (i j : I) (σ : SpinConfiguration N) :=
    c i * c j * (A (σ (θ (u j))) * A (σ (u i)))
  have hi (i j) : Integrable (Y i j) ν.toMeasure :=
    ((hc _).mul (hc _)).integrable_of_hasCompactSupport (.of_compactSpace _) |>.const_mul _
  have he (σ : SpinConfiguration N) : X σ * X (σ ∘ θ) = ∑ i, ∑ j, Y i j σ := by
    unfold X
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Y,Function.comp_apply]
    ring
  simp only [he] at hpos
  refine hpos.trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [Y,integral_const_mul,corr_shift ht]

/-- At offset -n, reflect layer d to layer -(n+d). -/
theorem layer_hankel (A : C(Spin N,ℝ)) (ht : IsTranslationInvariant ν)
    (v : Site) (u : I → Site) (c : I → ℝ)
    (hr : ∀ n : ℕ, ∃ (H : Set Site) (θ : Site → Site), ReflectionPositive ν.toMeasure H θ ∧
      (∀ i (d : ℕ), d • v + u i ∈ H) ∧
      ∀ i (d : ℕ), θ (d • v + u i) = u i - (n+d) • v) :
    HankelPositive (layer (corr ν A) v u c) := by
  intro J inst d b n
  obtain ⟨H,θ,hθ,hu,he⟩ := hr n
  have h := layer_form_nonneg ht A hθ (fun z : J × I => d z.1 • v + u z.2)
    (fun z => b z.1 * c z.2) (fun z => hu _ _)
  simp only [Fintype.sum_prod_type,he] at h
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [layer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hx : d i • v + u k - (u l - (n + d j) • v) =
      (n + d i + d j) • v + (u k - u l) := by
    simp only [add_smul]
    abel
  rw [hx]
  ring

theorem layer_axis_hankel (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (i : Fin 3) (u : I → Site) (hu : ∀ s, u s i = 0) (c : I → ℝ) :
    HankelPositive (layer (corr ν A) (Pi.single i 1) u c) := by
  apply layer_hankel A hr.stationary
  intro n
  refine ⟨_,_,hr.axis i (-(n:ℤ)),?_,?_⟩
  · intro s d
    change -(n:ℤ) ≤ 2 * (d • (Pi.single i 1 : Site) + u s) i
    simp [hu]
    omega
  · intro s d
    funext l
    by_cases hl : l = i <;> simp [axisReflection,hl,hu]
    omega

theorem layer_diagonal_hankel (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (u : I → Site) (hu : ∀ s, u s i + ε * u s j = 0) (c : I → ℝ) :
    HankelPositive (layer (corr ν A) (diagonalStep i j ε) u c) := by
  apply layer_hankel A hr.stationary
  intro n
  refine ⟨_,_,hr.diagonal i j hij ε hε (-(n:ℤ)),?_,?_⟩
  · intro s d
    change -(n:ℤ) ≤ (d • diagonalStep i j ε + u s) i +
      ε * (d • diagonalStep i j ε + u s) j
    have h := hu s
    rcases hε with rfl | rfl <;> simp [diagonalStep,hij,hij.symm] at h ⊢ <;> omega
  · intro s d
    have h := hu s
    funext l
    by_cases hl : l = i
    · subst l
      rcases hε with rfl | rfl <;>
        simp [diagonalReflection,diagonalStep,hij,hij.symm] at h ⊢ <;> omega
    by_cases hl' : l = j
    · subst l
      rcases hε with rfl | rfl <;>
        simp [diagonalReflection,diagonalStep,hij,hij.symm] at h ⊢ <;> omega
    · simp [diagonalReflection,diagonalStep,hl,hl']

private theorem transverse_swap (A : C(Spin N,ℝ)) (ht : IsTranslationInvariant ν)
    {θ : Site → Site}
    (hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure)
    (h0 : θ 0 = 0) (x y : Site) (he : θ x = -y) : corr ν A x = corr ν A y := by
  have hc : Continuous fun σ : SpinConfiguration N => A (σ 0) * A (σ x) :=
    (A.continuous.comp (continuous_apply 0)).mul (A.continuous.comp (continuous_apply x))
  have hi := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simp only [Function.comp_apply,h0,he] at hi
  exact hi.trans (corr_neg ht A y)

theorem frame_of_axis (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (i : Fin 3) (u : Fin 2 → Site) (hu : ∀ t, u t i = 0) :
    Frame (corr ν A) u (Pi.single i 1) := by
  have h (z) : transverseSite u z i = 0 := by
    simp [transverseSite,hu]
  have hc : HasCubicSymmetry ν := hr.cubic
  constructor
  · intro h0
    simpa using congrFun h0 i
  · intro I inst z c
    exact layer_axis_hankel hr A i _ (fun s => h (z s)) c
  · intro n x y
    apply transverse_swap A hr.stationary (hc.axis hr.stationary i 0)
    · ext l
      by_cases hl : l = i <;> simp [axisReflection,hl]
    · funext l
      by_cases hl : l = i <;> simp [axisReflection,hl,h,sub_eq_add_neg,add_comm]

theorem frame_of_diagonal (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (u : Fin 2 → Site) (hu : ∀ t, u t i + ε * u t j = 0) :
    Frame (corr ν A) u (diagonalStep i j ε) := by
  have h (z) : transverseSite u z i + ε * transverseSite u z j = 0 := by
    simp only [transverseSite,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    linear_combination z 0 * hu 0 + z 1 * hu 1
  have hc : HasCubicSymmetry ν := hr.cubic
  constructor
  · intro h0
    simpa [diagonalStep,hij] using congrFun h0 i
  · intro I inst z c
    exact layer_diagonal_hankel hr A i j hij ε hε _ (fun s => h (z s)) c
  · intro n x y
    apply transverse_swap A hr.stationary (hc.diagonal hr.stationary i j hij ε hε 0)
    · ext l
      simp [diagonalReflection]
    · have hx := h x
      have hy := h y
      funext l
      by_cases hl : l = i
      · subst l
        rcases hε with rfl | rfl <;>
          simp [diagonalStep,diagonalReflection,hij,hij.symm] at hx hy ⊢ <;> omega
      by_cases hl' : l = j
      · subst l
        rcases hε with rfl | rfl <;>
          simp [diagonalStep,diagonalReflection,hij,hij.symm] at hx hy ⊢ <;> omega
      · simp [diagonalStep,diagonalReflection,hl,hl',sub_eq_add_neg,add_comm]

theorem frame_axis (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (i : Fin 3) : Frame (corr ν A) (axisTransverse i) (Pi.single i 1) := by
  apply frame_of_axis hr A
  intro j
  exact Pi.single_eq_of_ne (Ne.symm (Fin.succAbove_ne i j)) _

theorem frame_diagonal (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (e : Equiv.Perm (Fin 3)) : Frame (corr ν A) (diagonalTransverse e) (diagonalNormal e) := by
  apply frame_of_diagonal hr A (e 0) (e 1) (e.injective.ne (by decide)) (-1) (.inr rfl)
  intro i
  fin_cases i <;> simp [diagonalTransverse,diagonalStep]

theorem regularInput_of_reflection {A : C(Spin N,ℝ)}
    (hr : IsReflectionPositiveState ν.toMeasure) (ha : Normalized ν A)
    {ρ : ProbabilityMeasure FrequencyTorus} (hρ : Represents (corr ν A) ρ) :
    RegularInput (corr ν A) ρ :=
  ⟨hρ, corr_tendsto_zero hr ha, frame_axis hr A, frame_diagonal hr A⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end

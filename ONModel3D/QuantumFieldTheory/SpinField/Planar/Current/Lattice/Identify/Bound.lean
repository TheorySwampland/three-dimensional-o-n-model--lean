module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear

/-!
# The uniform bound of the averaged bond by a magnetic norm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory Recovery
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Sphere (Below mirrorSquare)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {q : Field 2 → ℝ} {a : Spacing} {N : ℝ}

theorem marks_field (b : ℕ → Cut) (j : ℕ) : Measurable (marks b j) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have hs := measurableSet_lt (continuous_eval_const (F := Field 2) (b i.val).test).measurable
    (measurable_const (a := (b i.val).level))
  convert hs using 1
  ext ω
  simp [record]

theorem place_integral (hν : IsFreeBoundaryState betaChi ν) (T : ℕ) {F : Observable}
    (hF : Measurable F) : (∫ σ, place T F σ ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure :=
  Stress.Fixed.integral_translate hν (below T) hF

/-- The record means converge along a subsequence, and their limit keeps
the bound of the second moment. -/
private theorem limit_bound (hS : IsRawField S) (hl : Tendsto (law ν S z) atBot (𝓝 μ))
    {b : ℕ → Cut} (hb : Generates μ b) {j : ℕ} (hq : Upper ν S z q) (hr : Reads μ q N)
    {α : ℕ → Spacing} (hα : Tendsto α atTop atBot) {B D A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ k, (∫ σ, q (sampled z S (α k) σ) ^ 2 ∂ν.toMeasure) ≤ B)
    {g : ℕ → (Fin j → Bool) → ℝ} (hg : ∀ k s, |g k s| ≤ D)
    (hs : ∀ k, (∫ σ, g k (marks b j (sampled z S (α k) σ)) ^ 2 ∂ν.toMeasure) ≤ A ^ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ k, |∫ σ, g k (marks b j (sampled z S (α k) σ)) * q (sampled z S (α k) σ) ∂ν.toMeasure| <
      A * N + η := by
  have hc : IsCompact (Set.Icc (fun _ : Fin j → Bool => -D) fun _ => D) := isCompact_Icc
  obtain ⟨g₀, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := g) fun k =>
    ⟨fun s => (abs_le.mp (hg k s)).1, fun s => (abs_le.mp (hg k s)).2⟩
  have hlim' := tendsto_pi_nhds.mp hlim
  have ht (i : Fin j) : Continuous fun ω : Field 2 => ω (b i.val).test :=
    continuous_eval_const _
  have hm := marks_field b j
  have hP := hl.comp (hα.comp hφ.tendsto_atTop)
  have hsq := hq.continuous.pow 2
  have h₁ := record_limit (P := fun k => law ν S z (α (φ k))) hP ht (fun i => (hb.1 i.val).2)
    hq.continuous (B := B)
    (fun k => law_integrable hS z _ hsq.measurable (by
      simpa only [sq, Function.comp_apply] using
        ((hq.bounded (α (φ k))).mul (hq.bounded (α (φ k)))).integrable ν))
    (fun k => (law_integral hS z _ hsq.measurable).trans_le (hB _)) hlim'
  have h₂ := record_limit (P := fun k => law ν S z (α (φ k))) hP ht (fun i => (hb.1 i.val).2)
    (q := fun _ => 1) continuous_const (B := 1) (fun k => by simp) (fun k => by simp)
    (g := fun k s => g (φ k) s ^ 2) (g₀ := fun s => g₀ s ^ 2) fun s => (hlim' s).pow 2
  simp only [mul_one] at h₂
  have h₃ : (∫ ω, g₀ (marks b j ω) ^ 2 ∂μ.toMeasure) ≤ A ^ 2 := by
    refine le_of_tendsto h₂ (.of_forall fun k => ?_)
    have hf : Measurable fun ω => g (φ k) (marks b j ω) ^ 2 :=
      ((measurable_of_finite (g (φ k))).comp hm).pow_const 2
    exact (law_integral hS z (α (φ k)) hf).trans_le (hs _)
  have h₄ := hr b j g₀ (fun i => (hb.1 i).1) A hA h₃
  obtain ⟨k, hk⟩ := (h₁.abs.eventually_lt_const (h₄.trans_lt (lt_add_of_pos_right _ hη))).exists
  refine ⟨φ k, ?_⟩
  have hf : Measurable fun ω => g (φ k) (marks b j ω) * q ω :=
    ((measurable_of_finite (g (φ k))).comp hm).mul hq.continuous.measurable
  rw [← law_integral hS z (α (φ k)) hf]
  exact hk

/-- One constant for all magnetic tests above the plane. -/
theorem response_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (law ν S z) atBot (𝓝 μ)) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : Field 2 → ℝ) (N : ℝ), Upper ν S z q → Reads μ q N →
      ∀ η : ℝ, 0 < η → ∀ᶠ a : Spacing in atBot, ∀ i : Fin 3, |response ν S z q a i| ≤ A * N + η := by
  obtain ⟨A, B₁, hA, hB₁, hclip⟩ := clip_average hν ht
  obtain ⟨b, hb, hmean⟩ := exists_mean hS hc
  refine ⟨A, hA, fun q N hq hr η hη => eventually_all.mpr fun i => ?_⟩
  obtain ⟨B₀, hB₀⟩ := hq.square
  let B := max B₀ 1
  have hB : 0 < Real.sqrt B := Real.sqrt_pos.mpr (lt_max_of_lt_right one_pos)
  let e := η / (4 * Real.sqrt B)
  have he : 0 < e := by unfold e; positivity
  let D := B₁ / e
  have hD : 0 < D := div_pos hB₁ he
  have hDe : B₁ / D = e := by unfold D; field_simp
  obtain ⟨j, hj⟩ := hmean D hD (e ^ 2) (by positivity)
  by_contra hfail
  have hsmall : ∀ᶠ a : Spacing in atBot, a.val < 1 / 2 :=
    tendsto_spacing_zero.eventually_lt_const (by norm_num)
  obtain ⟨α, hα, h⟩ := exists_seq_forall_of_frequently ((not_eventually.mp hfail).and_eventually
    (hj.and (hB₀.and (hsmall.and ((cubeSize_grows.eventually (hclip D hD)).and
      (cubeSize_grows.eventually_gt_atTop 0))))))
  choose hbad hm' hq' ha' hy' hs' using h
  choose Y hY hy hYD hYA hYm using fun k => hy' k i
  have hloc (k : ℕ) := place_local (ha' k) (hy k)
  choose g hg hgs hgm using fun k => hm' k (place (depth (α k)) (Y k))
    ((hY k).1.comp (Measurable.of_eval fun _ => measurable_pi_apply _)) (hloc k)
    (fun σ => hYD k _)
  have hshift (k : ℕ) : (∫ σ, place (depth (α k)) (Y k) σ ^ 2 ∂ν.toMeasure) ≤ A ^ 2 := by
    refine le_trans (le_of_eq ?_) (hYA k)
    exact place_integral hν (depth (α k)) (F := fun σ => Y k σ ^ 2) ((hY k).1.pow_const 2)
  obtain ⟨k, hk⟩ := limit_bound hS hl hb hq hr hα hA.le (B := B)
    (fun k => (hq' k).trans (le_max_left _ _)) hg (fun k => (hgs k).trans (hshift k))
    (half_pos hη)
  refine hbad k ?_
  have hT := hYm k (depth (α k)) (depth_large ((ha' k).trans (by norm_num)))
  rw [hDe] at hT
  have hd := decompose (B := B) hν hS hq (fun i => (hb.1 i).1) (ha' k) he.le (hY k) (hy k) (hs' k) hT
    (hgm k) ((hq' k).trans (le_max_left _ _))
  have he' : 2 * (e * Real.sqrt B) = η / 2 := by unfold e; field_simp; norm_num
  rw [he'] at hd
  have h₁ := abs_sub_abs_le_abs_sub (response ν S z q (α k) i)
    (∫ σ, g k (marks b j (sampled z S (α k) σ)) * q (sampled z S (α k) σ) ∂ν.toMeasure)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end

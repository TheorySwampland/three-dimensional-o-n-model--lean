module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Induct
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Good

/-! The start of the merging: the amplitudes at the positions of the labels, section 四 of
research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {ι : Type} {P : Param} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem amp_mean (hs : IsSpinSymmetric ν) (x : Site) : ∫ σ, amp i j x σ ∂ν.toMeasure = 0 := by
  have h (k : Fin N) : ∫ σ : SpinConfiguration N, (σ x).val k ^ 2 ∂ν.toMeasure = 1 / N := by
    simpa only [Source.single_apply] using Source.single_mean hs k x
  have hc (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val k ^ 2 :=
    ((EuclideanSpace.proj k : _ →L[ℝ] ℝ).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x))).pow 2
  refine (integral_sub (f := fun σ => (σ x).val i ^ 2 + (σ x).val j ^ 2)
    (Source.integrable ν ((hc i).add (hc j))) (integrable_const (2 / (N:ℝ)))).trans ?_
  rw [Source.mean_add (hc i) (hc j), h, h, integral_const, probReal_univ, one_smul]
  ring

theorem amp_lip (x : Site) : Lip i j 1 (amp i j x) :=
  ⟨.single x 1, ⟨continuous_amp i j x, fun y => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num, fun σ σ' => by
      rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same, one_mul]⟩,
    by rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same]⟩

theorem amp_home {A : Set Site} {x : Site} (hx : x ∈ A) : Measurable[sites A] (amp i j x) := by
  have h : Measurable fun τ : A → Spin N =>
      (τ ⟨x, hx⟩).val i ^ 2 + (τ ⟨x, hx⟩).val j ^ 2 - 2 / (N:ℝ) := by
    have hk (k : Fin N) : Measurable fun s : Spin N => s.val k :=
      ((EuclideanSpace.proj k : _ →L[ℝ] ℝ).continuous.comp continuous_subtypeVal).measurable
    have hc (k : Fin N) : Measurable fun τ : A → Spin N => (τ ⟨x, hx⟩).val k :=
      (hk k).comp (measurable_pi_apply _)
    exact (((hc i).pow_const 2).add ((hc j).pow_const 2)).sub_const _
  exact h.comp (comap_measurable _)

/-- The size of one amplitude. -/
theorem amp_moment {β C : ℝ} (I : Input β i j ν C P) (hP : P.Fits)
    (hsym : IsSpinSymmetric ν)
    (h0 : ∀ x, link ν.toMeasure (amp i j x) (amp i j x) ≤ C * P.size 0 ^ 2) (x : Site) :
    Mom ν.toMeasure (1 * P.Λ * P.size 0) (amp i j x) := by
  have hs := hP.size_pos 0
  have hΛ := zero_le_one.trans hP.one
  intro p hp
  have hE : Envelope i j (.single x 1) (amp i j x) := ⟨continuous_amp i j x, fun y => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num, fun σ σ' => by
      rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same, one_mul]⟩
  have hw : Source.ampForm ν (Finsupp.single x (1:ℝ)).support (Finsupp.single x (1:ℝ)) i j ≤
      (Real.sqrt C * P.size 0) ^ 2 := by
    simp only [Source.ampForm, Finsupp.support_single _ (one_ne_zero (α := ℝ)), sum_singleton,
      Finsupp.single_eq_same, one_mul]
    rw [mul_pow, Real.sq_sqrt I.spread_nonneg]; exact h0 x
  have h := reading_moment I.setting hE (amp_mean hsym x) (by positivity) hw
    (p := p) (by omega)
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ p)
  have hK : (1:ℝ) ≤ (P.K:ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast hP.K)
  have h1 : 640 * Real.sqrt C ≤ P.Λ := by
    refine le_of_sq_le_sq ?_ hΛ
    rw [mul_pow, Real.sq_sqrt I.spread_nonneg]
    refine le_trans ?_ I.norm
    have h2 := mul_le_mul_of_nonneg_right hK I.spread_nonneg
    linarith [I.spread_nonneg]
  calc 640 * p * (Real.sqrt C * P.size 0) = p * (640 * Real.sqrt C * P.size 0) := by ring
    _ ≤ p * (1 * P.Λ * P.size 0) := by rw [one_mul]; gcongr

/-- The amplitudes at the positions of the labels. -/
def startDress (i j : Fin N) (x : ι → Site) : Dress ι (SpinConfiguration N) Unit where
  coef _ := 1
  read _ k := amp i j (x k)
  filter _ := .single 0 1
  lip _ := 1
  count _ := 1

variable [Fintype ι] [DecidableEq ι]

/-- A product over blocks which contain every label once. -/
theorem prod_mass {D : Finset (Finset (Option ι))} (hD : Family D)
    (hc : ∀ k, ∃ C ∈ D, some k ∈ C) (h : ι → ℝ) : ∏ C ∈ D, mass h C = ∏ k, h k := by
  have e : ∏ C ∈ D, mass h C = ∏ q ∈ D.biUnion id, q.elim 1 h :=
    (prod_biUnion hD.disjoint).symm
  have hs : univ.map .some ⊆ D.biUnion id := fun q hq => by
    obtain ⟨k, -, rfl⟩ := mem_map.1 hq
    obtain ⟨C, hC, hk⟩ := hc k
    exact mem_biUnion.2 ⟨C, hC, hk⟩
  rw [e, ← prod_subset hs fun q _ hq => ?_, prod_map]
  · rfl
  · cases q with
    | none => rfl
    | some k => exact absurd (mem_map.2 ⟨k, mem_univ k, rfl⟩) hq

theorem start_valid {β C : ℝ} (I : Input β i j ν C P) (hP : P.Fits) (hs : IsSpinSymmetric ν)
    (h0 : ∀ x, link ν.toMeasure (amp i j x) (amp i j x) ≤ C * P.size 0 ^ 2)
    (h : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure) (x : ι → Site) (E : Set Site)
    (Z : SpinConfiguration N → ℝ) {D : Finset (Finset (Option ι))} (hD : Family D)
    (hc : ∀ k, ∃ C ∈ D, some k ∈ C) (hl : ∑ C ∈ D, #C ≤ P.d) :
    (tower P i j ν h x E Z).Valid ∅ (fun _ k => amp i j (x k)) (P.Λ ^ Fintype.card ι) 0 0 0
      (initial D) (startDress i j x) where
  family := hD
  entry k := by
    have hm (r : ℕ) : Measurable[sites (ball (x k) r)] (amp i j (x k)) :=
      amp_home fun c => by simp
    exact
    { time := le_rfl
      pos := one_pos
      lip := fun _ => amp_lip (x k)
      mean := fun _ => amp_mean hs (x k)
      filter := .inl rfl
      moment := fun _ => by
        change Mom _ _ (avg _ (.single 0 1) (amp i j (x k)))
        rw [avg_single]; exact amp_moment I hP hs h0 (x k)
      count := le_rfl
      home := fun _ => hm _
      home' := fun _ => by
        change Measurable[sites (ball (x k) _)] (avg _ (.single 0 1) (amp i j (x k)))
        rw [avg_single]; exact hm _ }
  total := by
    refine le_of_eq_of_le (sum_congr rfl fun C _ => ?_) hl
    rw [load, card_eq_sum_ones]
    exact sum_congr rfl fun q _ => by cases q <;> rfl
  budget _ := by
    change |(1:ℝ)| * ∏ C ∈ D, mass (fun _ => 1 * P.Λ * P.size 0) C ≤ _
    rw [prod_mass hD hc, abs_one, one_mul, prod_const, one_mul, mul_pow, Finset.card_univ]
    refine le_of_eq (congrArg _ ?_)
    simp [Tower.weight, initial, tower]
  keep _ hi := absurd hi (notMem_empty _)
  same _ _ _ _ := rfl
  coef _ _ := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end

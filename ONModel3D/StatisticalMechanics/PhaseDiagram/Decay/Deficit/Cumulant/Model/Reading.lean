module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Dress

/-! The calculus of readings of the amplitudes, section 二 of
research/phase-diagram/work/deficit-merge.md. A reading has an envelope: its difference at two
configurations is at most the weighted sum of the differences of the amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory

variable {N : ℕ+}

/-- The shift of a configuration. -/
def move (z : Site) (σ : SpinConfiguration N) : SpinConfiguration N := fun x => σ (x + z)

/-- The sites which a function reads. -/
@[instance_reducible] def sites (A : Set Site) : MeasurableSpace (SpinConfiguration N) :=
  MeasurableSpace.comap (fun σ (x : A) => σ x) inferInstance

/-- The nonnegative weight `w` is an envelope of `F`. -/
structure Envelope (i j : Fin N) (w : Site →₀ ℝ) (F : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous F
  nonneg : ∀ x, 0 ≤ w x
  le : ∀ σ σ', |F σ - F σ'| ≤ ∑ x ∈ w.support, w x * |amp i j x σ - amp i j x σ'|

/-- Readings with an envelope of the total weight `a` at most. -/
def Lip (i j : Fin N) (a : ℝ) (F : SpinConfiguration N → ℝ) : Prop :=
  ∃ w : Site →₀ ℝ, Envelope i j w F ∧ ∑ x ∈ w.support, w x ≤ a

theorem continuous_move (z : Site) : Continuous (move (N := N) z) :=
  continuous_pi fun x => continuous_apply (x + z)

theorem continuous_amp (i j : Fin N) (x : Site) : Continuous (amp i j x) := by
  have h (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val k :=
    (EuclideanSpace.proj k : _ →L[ℝ] ℝ).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x))
  exact (((h i).pow 2).add ((h j).pow 2)).sub continuous_const

theorem amp_move (i j : Fin N) (x z : Site) (σ : SpinConfiguration N) :
    amp i j x (move z σ) = amp i j (x + z) σ := rfl

theorem sites_le (A : Set Site) : sites (N := N) A ≤ MeasurableSpace.pi :=
  (Measurable.of_eval fun x : A => measurable_pi_apply x.1).comap_le

theorem sites_mono {A B : Set Site} (h : A ⊆ B) : sites (N := N) A ≤ sites B := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(fun σ (x : A) => σ ⟨x.1, h x.2⟩) ⁻¹' t, ?_, rfl⟩
  exact (Measurable.of_eval fun x : A => measurable_pi_apply (⟨x.1, h x.2⟩ : B)) ht

theorem sites_move {A : Set Site} {F : SpinConfiguration N → ℝ} (z : Site)
    (h : Measurable[sites A] F) :
    Measurable[sites {y | y - z ∈ A}] fun σ => F (move z σ) := by
  refine Measurable.comp (mβ := sites A) h ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(fun (σ : {y | y - z ∈ A} → Spin N) (x : A) =>
    σ ⟨x.1 + z, by simp [x.2]⟩) ⁻¹' t, ?_, rfl⟩
  exact (Measurable.of_eval fun x : A => measurable_pi_apply _) ht

/-- A larger set of sites gives the same weighted sum. -/
theorem sum_subset {w : Site →₀ ℝ} {S : Finset Site} (h : w.support ⊆ S) (f : Site → ℝ) :
    ∑ x ∈ w.support, w x * f x = ∑ x ∈ S, w x * f x :=
  Finset.sum_subset h fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_mul]

theorem total_subset {w : Site →₀ ℝ} {S : Finset Site} (h : w.support ⊆ S) :
    ∑ x ∈ w.support, w x = ∑ x ∈ S, w x :=
  Finset.sum_subset h fun _ _ hx => Finsupp.notMem_support_iff.1 hx

variable {i j : Fin N} {v w : Site →₀ ℝ} {F G : SpinConfiguration N → ℝ} {a b A B : ℝ}

theorem Envelope.total_nonneg (h : Envelope i j w F) : 0 ≤ ∑ x ∈ w.support, w x :=
  sum_nonneg fun _ _ => h.nonneg _

/-- A combination of two envelopes. -/
theorem lip_combine {H : SpinConfiguration N → ℝ} (hF : Lip i j a F) (hG : Lip i j b G)
    (hH : Continuous H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ σ σ', |H σ - H σ'| ≤ A * |F σ - F σ'| + B * |G σ - G σ'|) :
    Lip i j (A * a + B * b) H := by
  obtain ⟨v, hv, ha⟩ := hF
  obtain ⟨w, hw, hb⟩ := hG
  have hs : (A • v + B • w).support ⊆ v.support ∪ w.support :=
    Finsupp.support_add.trans (union_subset_union Finsupp.support_smul Finsupp.support_smul)
  have e (f : Site → ℝ) : ∑ x ∈ (A • v + B • w).support, (A • v + B • w) x * f x =
      A * ∑ x ∈ v.support, v x * f x + B * ∑ x ∈ w.support, w x * f x := by
    rw [sum_subset hs, sum_subset subset_union_left, sum_subset subset_union_right, mul_sum,
      mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp; ring
  refine ⟨A • v + B • w, ⟨hH, fun x => ?_, fun σ σ' => ?_⟩, ?_⟩
  · have := hv.nonneg x
    have := hw.nonneg x
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · rw [e]
    exact (h σ σ').trans (add_le_add (mul_le_mul_of_nonneg_left (hv.le σ σ') hA)
      (mul_le_mul_of_nonneg_left (hw.le σ σ') hB))
  · have := e fun _ => 1
    simp only [mul_one] at this
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hA) (mul_le_mul_of_nonneg_left hb hB)

theorem lip_zero : Lip (N := N) i j 0 fun _ => 0 :=
  ⟨0, ⟨continuous_const, fun _ => le_rfl, by simp⟩, by simp⟩

theorem lip_mono (h : a ≤ b) (hF : Lip i j a F) : Lip i j b F :=
  have ⟨w, hw, ha⟩ := hF
  ⟨w, hw, ha.trans h⟩

/-- A contraction of a reading. -/
theorem lip_comp {H : SpinConfiguration N → ℝ} (hF : Lip i j a F) (hH : Continuous H)
    (h : ∀ σ σ', |H σ - H σ'| ≤ |F σ - F σ'|) : Lip i j a H :=
  have ⟨w, hw, ha⟩ := hF
  ⟨w, ⟨hH, hw.nonneg, fun σ σ' => (h σ σ').trans (hw.le σ σ')⟩, ha⟩

theorem lip_continuous (h : Lip i j a F) : Continuous F := h.choose_spec.1.continuous

theorem lip_tame (h : Lip i j a F) : Tame F := by
  have hc := lip_continuous h
  obtain ⟨A, hA⟩ := (isCompact_range hc.abs).bddAbove
  exact ⟨hc.measurable, A, fun σ => hA ⟨σ, rfl⟩⟩

theorem lip_move (z : Site) (h : Lip i j a F) : Lip i j a fun σ => F (move z σ) := by
  obtain ⟨w, hw, ha⟩ := h
  let e : Site ↪ Site := addRightEmbedding z
  have h1 (f : Site → ℝ) : ∑ x ∈ (w.embDomain e).support, w.embDomain e x * f x =
      ∑ x ∈ w.support, w x * f (x + z) := by
    rw [Finsupp.support_embDomain, sum_map]
    exact sum_congr rfl fun x _ => by rw [Finsupp.embDomain_apply_self]; rfl
  refine ⟨w.embDomain e, ⟨hw.continuous.comp (continuous_move z), fun x => ?_, fun σ σ' => ?_⟩, ?_⟩
  · by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [Finsupp.embDomain_apply_self]; exact hw.nonneg y
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hx]
  · rw [h1]; exact hw.le _ _
  · have := h1 fun _ => 1
    simp only [mul_one] at this
    rw [this]; exact ha

theorem lip_clip (T : ℝ) (h : Lip i j a F) : Lip i j a (clip T F) := by
  refine lip_comp h (continuous_const.max ((lip_continuous h).min continuous_const))
    fun σ σ' => ?_
  rw [clip, clip, max_comm (-T), max_comm (-T)]
  exact (abs_max_sub_max_le_abs _ _ _).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))

/-- The calculus of the readings of the amplitudes in a state with invariant shifts. -/
def calculus (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (h : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure) : Calculus ν.toMeasure where
  move := move
  measure := h
  move_zero σ := funext fun x => congrArg σ (add_zero x)
  move_comm z w σ := funext fun x => congrArg σ (add_right_comm x z w)
  field := sites
  field_le := sites_le
  field_mono := sites_mono
  field_move z hF := sites_move z hF
  Lip := Lip i j
  tame := lip_tame
  mono := lip_mono
  zero := lip_zero
  shift := lip_move
  add {a b F G} hF hG := by
    have h := lip_combine (H := fun σ => F σ + G σ) hF hG
      ((lip_continuous hF).add (lip_continuous hG)) zero_le_one zero_le_one fun σ σ' => by
        rw [one_mul, one_mul, add_sub_add_comm]; exact abs_add_le _ _
    rwa [one_mul, one_mul] at h
  smul {a F} c hF := by
    have h := lip_combine (H := fun σ => c * F σ) hF hF
      (continuous_const.mul (lip_continuous hF)) (abs_nonneg c) le_rfl fun σ σ' => by
        rw [zero_mul, add_zero, ← mul_sub, abs_mul]
    rwa [zero_mul, add_zero] at h
  sub_const c hF := lip_comp hF ((lip_continuous hF).sub continuous_const) fun σ σ' => by simp
  clip T _ hF := lip_clip T hF
  mul {a b A B F G} hF hG hA hB := by
    obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
    have hA0 := (abs_nonneg _).trans (hA σ₀)
    have hB0 := (abs_nonneg _).trans (hB σ₀)
    refine lip_combine hG hF ((lip_continuous hF).mul (lip_continuous hG)) hA0 hB0 fun σ σ' => ?_
    rw [show F σ * G σ - F σ' * G σ' = F σ * (G σ - G σ') + G σ' * (F σ - F σ') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hA σ) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hB σ') (abs_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end

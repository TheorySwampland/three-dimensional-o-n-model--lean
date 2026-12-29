module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.PairProbability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Quantize

/-! The label of the two box forecasts is chosen before the test and
before any output partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Filter MeasureTheory Finset
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)

variable {Ω I J : Type} {A B D Z X : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → I} {v : Ω → J}
    {K H : Ω × Ω → ℝ}

theorem two_box (hA : A ≤ m) (hB : B ≤ m) (hD : D ≤ m) (hX : X ≤ D)
    (hu : Measurable[A] u) (hv : Measurable[B] v)
    (hJK : Joint μ A (B ⊔ D) K) (hJH : Joint μ B (A ⊔ D) H)
    {ε : ℝ} (hε : 0 < ε) :
    let error := (∫ q, |K q - project μ u K q| ∂μ.prod μ) +
      ∫ q, |H q - project μ v H q| ∂μ.prod μ
    ∃ n : ℕ, ∀ {L : MeasurableSpace Ω}, Z ≤ L → L ≤ X →
      Measurable[L] (labels (m := m) μ X (fun ω => (u ω,v ω)) n) →
      ∀ {T : Type} [Fintype T] {F : T → Ω → ℝ} {W : T → Ω × (Ω × Ω) → ℝ},
        (∀ i, Measurable[X] (F i)) →
        (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
        (∀ i, Measurable[A.prod (B.prod Z)] (W i)) →
        (∀ i q, 0 ≤ W i q) → (∀ q, ∑ i, W i q = 1) →
        |∫ ω, ∑ i, centered (m := m) μ L (F i) ω * W i (ω,(ω,ω)) ∂μ| ≤ error + ε := by
  let b (ω : Ω) := (u ω,v ω)
  have hb : Measurable b := (hu.mono hA le_rfl).prodMk (hv.mono hB le_rfl)
  obtain ⟨n,hn⟩ := refine_label (m := m) (μ := μ) (hX.trans hD) hb hε
  refine ⟨n,fun {L} hZ hLX hLab {T} _ {F} {W} hFm hF hWm hW₀ hW₁ => ?_⟩
  have hZ' := hZ.trans (hLX.trans hX)
  have hZm := hZ'.trans hD
  have hw (i : T) : Measurable[m.prod (m.prod m)] (W i) :=
    (hWm i).mono (MeasurableSpace.prod_mono hA (MeasurableSpace.prod_mono hB hZm)) le_rfl
  have hWb (i : T) (q : Ω × (Ω × Ω)) : |W i q| ≤ 1 := by
    rw [abs_of_nonneg (hW₀ i q),← hW₁ q]
    exact single_le_sum (fun j _ => hW₀ j q) (mem_univ i)
  let V (k : I × J) (i : T) (ω : Ω) := secondAverage (m := m) μ u v (W i) k.1 k.2 ω
  have hVp (k : I × J) (ω : Ω) : (∀ i, 0 ≤ V k i ω) ∧ ∑ i, V k i ω = 1 :=
    secondAverage_prob (m := m) (μ := μ) (u := u) (v := v) hWm hA hB hZm hW₀ hW₁ _ _ _
  have hVm (k : I × J) (i : T) : Measurable[L] (V k i) :=
    (secondAverage_measurable (m := m) (μ := μ) (u := u) (v := v) hA hB (hWm i) k.1 k.2).mono hZ le_rfl
  have hSmall := hn hLX hLab hFm hF hVm
    (fun k i ω => (hVp k ω).1 i) (fun k ω => (hVp k ω).2)
  let G (q : Ω × (Ω × Ω)) := ∑ i, centered (m := m) μ L (F i) q.2.2 * W i q
  have hG : Measurable[A.prod (B.prod D)] G :=
    Finset.measurable_fun_sum _ fun i _ =>
      (((centered_measurable (m := m) (μ := μ) hLX (hFm i)).mono hX le_rfl).comp
        (measurable_snd.comp measurable_snd)).mul
        ((hWm i).mono (MeasurableSpace.prod_mono le_rfl
          (MeasurableSpace.prod_mono le_rfl hZ')) le_rfl)
  have hGb (q : Ω × (Ω × Ω)) : |G q| ≤ 1 := by
    unfold G
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [← hW₁ q]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hW₀ i q)]
    exact mul_le_of_le_one_left (hW₀ i q) (centered_bound (m := m) (μ := μ) (L := L) (hF i) _)
  have he (ω : Ω) : secondAverage (m := m) μ u v G (u ω) (v ω) ω =
      score (m := m) μ L F V (b ω) ω :=
    secondAverage_sum (m := m) (μ := μ) (u := u) (v := v) hw hWb (fun i => centered (m := m) μ L (F i) ω) (u ω) (v ω) ω
  have hPair := pair_resample (m := m) hA hB hD hu hv hJK hJH hG hGb
  simp_rw [he] at hPair
  have ht (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (ht _ _).trans (add_le_add hPair hSmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end

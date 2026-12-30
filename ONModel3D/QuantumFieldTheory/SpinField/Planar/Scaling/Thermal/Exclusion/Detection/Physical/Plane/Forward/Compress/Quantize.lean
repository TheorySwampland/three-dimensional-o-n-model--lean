module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Error

/-! For a finite input alphabet, quantizing all the likelihoods
produces a finite output alphabet of controlled size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Recovery.Relay.Label (code decode code_error decode_unit measurable_code)
open scoped Classical Topology

namespace Compress

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I] {N : ℕ}

structure Scheme (μ : I → Measure Ω) (S : Type) [Fintype S] [MeasurableSpace S] (ε : ℝ) where
  key : Ω → S
  measurable : Measurable key
  weight : I → S → ℝ
  unit : ∀ i s, weight i s ∈ Set.Icc (0:ℝ) 1
  total : ∀ i, ∑ s, weight i s = 1
  law : S → Measure Ω
  prob : ∀ s, IsProbabilityMeasure (law s)
  error : ∀ (i : I) (F : S → Ω → ℝ), (∀ s, Measurable (F s)) → (∀ s x, |F s x| ≤ 1) →
    |(∫ x, F (key x) x ∂μ i) - ∑ s, weight i s * ∫ x, F s x ∂law s| ≤ ε

omit [Fintype I] in
private theorem choose {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hl : ∀ i, μ i ≤ ν) {b : Ω → S} (hb : Measurable b) (w : I → S → ℝ)
    (hw : ∀ i s, |w i s| ≤ 1) {δ ε : ℝ} (he : ν.real Set.univ * (δ * 2) ≤ ε)
    (ha : ∀ i, ∀ᵐ x ∂ν, |((μ i).rnDeriv ν x).toReal - w i (b x)| ≤ δ) :
    Nonempty (Scheme μ S ε) := by
  let y (i : I) (s : S) := (μ i).real (b ⁻¹' {s})
  have hY i : ∑ s, y i s = 1 := total (μ := μ i) hb
  let ρ := μ (Classical.arbitrary I)
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  refine ⟨⟨b,hb,y,fun i s => ⟨measureReal_nonneg,?_⟩,hY,
    fun s => draw ν ρ (b ⁻¹' {s}),fun _ => inferInstance,?_⟩⟩
  · exact (Finset.single_le_sum (f := y i) (fun _ _ => measureReal_nonneg)
      (Finset.mem_univ s)).trans_eq (hY i)
  intro i F hF hB
  exact (redraw_error (ρ := ρ) (hl i) hb (hw i) (ha i) hF hB).trans he

theorem quantize (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) {ε : ℝ} (he : (Fintype.card I:ℝ) * (1/N * 2) ≤ ε) :
    Nonempty (Scheme μ (I → Fin (N+1)) ε) := by
  let ν := Measure.sum μ
  have hv : ν Set.univ = Fintype.card I := by
    simp [ν]
  have : IsFiniteMeasure ν := ⟨by rw [hv]; exact ENNReal.natCast_lt_top _⟩
  let b (x : Ω) (i : I) := code N (((μ i).rnDeriv ν x).toReal)
  have hb : Measurable b := Measurable.of_eval fun i =>
    (measurable_code N).comp ((μ i).measurable_rnDeriv ν).ennreal_toReal
  have hw (i : I) (s : I → Fin (N+1)) : |decode N (s i)| ≤ 1 :=
    (abs_of_nonneg (decode_unit N (s i)).1).trans_le (decode_unit N (s i)).2
  have he' : ν.real Set.univ * (1/(N:ℝ) * 2) ≤ ε := by
    rwa [measureReal_def,hv,ENNReal.toReal_natCast]
  refine choose μ (ν := ν) (Measure.le_sum μ) hb (fun i (s : I → Fin (N+1)) => decode N (s i))
    hw he' fun i => ?_
  have hl : μ i ≤ ν := Measure.le_sum μ i
  have ha : ∀ᵐ x ∂ν, |((μ i).rnDeriv ν x).toReal - decode N (b x i)| ≤ 1/(N:ℝ) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hl] with x hx
    exact code_error hN ⟨ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩
  exact ha

theorem precision (I : Type) [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (Fintype.card I:ℝ) * (1/N * 2) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((Fintype.card I:ℝ) * 2 / ε))
  have hn : 0 < (N:ℝ) := (le_max_left ..).trans_lt hN
  refine ⟨N,Nat.cast_pos.mp hn,?_⟩
  rw [show (Fintype.card I:ℝ) * (1/N * 2) = Fintype.card I * 2 / (N:ℝ) by ring,
    div_le_iff₀ hn,mul_comm ε]
  exact ((div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hN)).le

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end

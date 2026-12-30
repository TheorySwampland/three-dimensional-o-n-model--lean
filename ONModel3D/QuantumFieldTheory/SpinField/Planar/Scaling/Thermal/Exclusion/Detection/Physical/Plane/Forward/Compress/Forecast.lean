module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Mixture

/-! Transfer a bounded prediction estimate through an approximate
model of the observation channel, then through its finite report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Recovery.Relay.Label (integrable_bound)
open scoped Classical Topology

namespace Compress

variable {Ω I S T : Type} [MeasurableSpace Ω] [Fintype S] [Fintype T]
    {K A Y : Set Site} {b : Ω → S} {g : Patch.Spin → T} {F : S → T → Reading}
    {d : ℝ} {ρ : Measure (Ω × Patch.Spin)} {ν : I → Measure Ω} {key : Patch.Spin → I}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [∀ i, IsProbabilityMeasure (ν i)]

theorem joint_int (hk : Measurable key) {f : Ω × Patch.Spin → ℝ}
    (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    Integrable (fun σ => ∫ w, f (w,σ) ∂ν (key σ)) vacuum := by
  have hm : Measurable (fun p : I × Patch.Spin => ∫ w, f (w,p.2) ∂ν p.1) :=
    measurable_from_prod_countable_right fun i =>
      (hf.stronglyMeasurable.integral_prod_left' (μ := ν i)).measurable
  refine integrable_bound (C := 1) (hm.comp (hk.prodMk measurable_id))
    (.of_forall fun σ => ?_)
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (integrable_const _)
    (.of_forall fun w => hb (w,σ))).trans_eq (by rw [integral_const,probReal_univ,one_smul]))

theorem Scheme.oracle (a : Scheme ν S d) (hk : Measurable key) (hK : K ⊆ A)
    {ε δ : ℝ} (hm : Models ρ (A ∪ Y) key ν ε) (hp : Predicts ρ A K Y δ) :
    Oracle A K Y (a.report key) (2*(δ + ε + d)) := by
  have : ∀ s, IsProbabilityMeasure (a.law s) := a.prob
  intro T _ _ _ g hg hy
  obtain ⟨r,hr⟩ := hp g hg hy
  let R s := r.average (a.law s)
  have hs (s) : Split (R s) := r.average_split _
  refine ⟨R,hs,fun s i => r.average_ring _ _,?_⟩
  intro F hf hd hb
  let f (q : Ω × Patch.Spin) := r.score g F (a.key q.1) q
  let V σ := ∫ w, f (w,σ) ∂ν (key σ)
  let W := discrepancy g (a.report key) R F
  have h₁ : |∫ q, f q ∂ρ| ≤ δ := hr _ a.measurable F hf hd hb
  have hf' : Measurable f := r.joint_measurable hg a.measurable hf
  have hb' (q) : |f q| ≤ 1 := r.score_bound g hb _ _
  have h₂ : |(∫ q, f q ∂ρ) - ∫ σ, V σ ∂vacuum| ≤ ε :=
    hm f hf' hb' fun w => r.score_on hy hd hK (a.key w) w
  have hV : Integrable V vacuum := joint_int (ν := ν) hk hf' hb'
  have hW : Integrable W vacuum := discrepancy_int hg (a.split hk) hs hf hb
  have h₃ : |(∫ σ, V σ ∂vacuum) - (∫ σ, W σ ∂vacuum)/2| ≤ d := by
    rw [← integral_div,← integral_sub hV (hW.div_const 2)]
    refine abs_integral_le_integral_abs.trans ?_
    exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const _) (.of_forall (a.score_error key r hg hf hb))).trans_eq
        (by rw [integral_const,probReal_univ,one_smul])
  change |∫ σ, W σ ∂vacuum| ≤ _
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end

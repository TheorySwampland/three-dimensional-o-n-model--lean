module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Response

/-! Average the probability vector with the fixed law attached
to each cell. These new predictions use only the ring. -/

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

namespace Response

variable (r : Response K Ω T) (μ : Measure Ω) [IsProbabilityMeasure μ]

def average (i : T) (σ : Patch.Spin) := ∫ w, r.read i (w,σ) ∂μ

theorem average_measurable (i : T) : Measurable (r.average μ i) :=
  ((r.measurable i).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

omit [IsProbabilityMeasure μ] in
theorem average_ring (i : T) : DependsOn (r.average μ i) K :=
  fun _ _ h => integral_congr_ae (.of_forall fun w => r.ring w i h)

theorem read_int (i : T) (σ : Patch.Spin) :
    Integrable (fun w => r.read i (w,σ)) μ :=
  integrable_bound ((r.measurable i).comp (measurable_id.prodMk measurable_const))
    (.of_forall fun w => ((r.split w).1 i).abs σ)

theorem average_split : Split (r.average μ) := by
  constructor
  · refine fun i => ⟨r.average_measurable μ i,fun σ => ⟨?_,?_⟩⟩
    · exact integral_nonneg fun w => (((r.split w).1 i).2 σ).1
    exact (integral_mono (r.read_int μ i σ) (integrable_const (1:ℝ))
      fun w => (((r.split w).1 i).2 σ).2).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  intro σ
  unfold average
  rw [← integral_finsetSum _ fun i _ => r.read_int μ i σ]
  simp_rw [show ∀ w, ∑ i, r.read i (w,σ) = 1 from fun w => (r.split w).2 σ]
  rw [integral_const,probReal_univ,one_smul]

omit [Fintype S] in
theorem average_score (g : Patch.Spin → T) (F : S → T → Reading) (s : S) (σ : Patch.Spin) :
    (∫ w, r.score g F s (w,σ) ∂μ) =
      (F s (g σ) σ - ∑ i, F s i σ * r.average μ i σ)/2 := by
  have hi (i : T) : Integrable (fun w => F s i σ * r.read i (w,σ)) μ :=
    (r.read_int μ i σ).const_mul _
  simp only [score,integral_div]
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul,average]

end Response

namespace Scheme

variable [MeasurableSpace S] (a : Scheme ν S d)

def report (key : Patch.Spin → I) (s : S) (σ : Patch.Spin) := a.weight (key σ) s

theorem split [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hk : Measurable key) : Split (a.report key) :=
  ⟨fun s => ⟨(measurable_of_countable (fun i => a.weight i s)).comp hk,
    fun σ => a.unit (key σ) s⟩,fun _ => a.total _⟩

theorem on_table (hk : DependsOn key A) (s : S) : DependsOn (a.report key s) A :=
  fun _ _ h => congrArg (fun i => a.weight i s) (hk h)

theorem score_error [MeasurableSpace T] [MeasurableSingletonClass T]
    (key : Patch.Spin → I) (r : Response K Ω T)
    (hg : Measurable g) (hf : ∀ s i, Measurable (F s i))
    (hb : ∀ s i σ, |F s i σ| ≤ 1) (σ : Patch.Spin) :
    |(∫ w, r.score g F (a.key w) (w,σ) ∂ν (key σ)) -
      discrepancy g (a.report key) (fun s => r.average (a.law s)) F σ / 2| ≤ d := by
  have : ∀ s, IsProbabilityMeasure (a.law s) := a.prob
  have h := a.error (key σ) (fun s w => r.score g F s (w,σ))
    (fun s => (r.score_measurable hg hf s).comp (measurable_id.prodMk measurable_const))
    (fun s w => r.score_bound g hb s (w,σ))
  simp only [Response.average_score,← mul_div_assoc,← Finset.sum_div] at h
  exact h

end Scheme
end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end

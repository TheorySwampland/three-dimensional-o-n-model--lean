module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition

/-! Extend the local scores by zero outside the comparison domain
and pay for every possible exploration under the matched joint law.
No product bound is imposed after conditioning on a probe history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Gap.Report (Test)
open scoped ProbabilityTheory

variable {Λ Ω U V Y : Type} [MeasurableSpace Λ] [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {D A : Finset Site}

def restrict (P : Probe.World Λ D) : Probe.World Λ D where
  toBlocks := P.toBlocks
  law := P.law
  stay := P.stay
  congr := P.congr
  test := P.test
  tower := P.tower
  boundary := P.boundary
  score v σ := if v ∈ D then P.score v σ else 0
  managed v := by
    by_cases hv : v ∈ D
    · simpa only [ite_eq_left hv] using P.managed v
    · simp only [ite_eq_right hv]
      exact ⟨measurable_const,fun _ => by norm_num⟩
  positive v σ := by split; exact P.positive v σ; exact le_rfl
  known := by
    intro v σ τ he
    simp only [P.known _ _ _ he]
  probe := by
    intro v T σ τ hv hT he f d hf hl
    simp only [ite_eq_left hv]
    exact P.probe hv hT he hf hl

theorem Endpoints.restrict {ρ : Measure Λ} {P : Probe.World Λ D}
    {l : Kernel Λ U} {r : Kernel Λ V} (h : Endpoints P ρ A l r) :
    Endpoints (Band.restrict P) ρ A l r := ⟨h.stationary,h.near,h.far⟩

variable [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    {m n : ℕ} {ε C : ℝ}

namespace Realization

variable (T : Realization Λ μ x z R m n ε)

def score (v : Site) (p : Y × Λ) := (restrict (T.world p.1)).score v p.2

theorem measurable_score (v : Site) : Measurable (T.score v) := by
  change Measurable (fun p : Y × Λ => if v ∈ domain n then (T.world p.1).score v p.2 else 0)
  by_cases hv : v ∈ domain n
  · simpa only [ite_eq_left hv] using T.measurable v hv
  · simp only [ite_eq_right hv]
    exact measurable_const

theorem samples (hε : 0 < ε) :
    Probe.Samples (μ.map R ⊗ₘ T.posterior) T.score ε := by
  refine ⟨T.measurable_score, fun v p => ?_, fun S hS => ?_⟩
  · let P := restrict (T.world p.1)
    exact ⟨P.positive v p.2,(le_abs_self _).trans ((P.managed v).2 p.2)⟩
  · by_cases hs : S ⊆ domain n
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) (T.product S hs hS)
      exact Finset.prod_congr rfl fun v hv => ite_eq_left (hs hv)
    · obtain ⟨v,hv,hd⟩ := Finset.not_subset.mp hs
      have he (p : Y × Λ) : ∏ i ∈ S, T.score i p = 0 :=
        Finset.prod_eq_zero hv (ite_eq_right hd)
      simp only [he, integral_zero]
      exact pow_nonneg hε.le _

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end

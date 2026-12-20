module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Temperature

/-! Remaining one-component inputs. At an ordered temperature no further
mixture, extremality or measurability assumption is required once every
ergodic stationary state attains an endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {β : ℝ}

theorem classification_one_iff (hβ : 0 ≤ β) :
    (∃ phase : MagnetizationSphere 1 β → ProbabilityMeasure (SpinConfiguration 1),
      ClassifiesPhases β phase) ↔
    ∀ ν : ProbabilityMeasure (SpinConfiguration 1), IsErgodicGibbsState β ν →
      ‖magnetization ν‖ = spontaneousMagnetization 1 β := by
  rw [classification_iff]
  refine ⟨And.left,fun h => ⟨h,?_,?_⟩⟩
  · intro μ ν hμ hν he
    let v : MagnetizationSphere 1 β :=
      ⟨magnetization μ,by rw [Metric.mem_sphere,dist_zero_right,h μ hμ]⟩
    exact (unique_stationary_at_endpoint hβ v).unique
      ⟨hμ.2.1,hμ.1,rfl⟩ ⟨hν.2.1,hν.1,he.symm⟩
  · exact fun ν hν => pure_of_maximal_one hβ hν.2.1 hν.1 (h ν hν)

theorem endpoint_length_of_ordered_input
    (h : ∀ b : ℝ, criticalBeta 1 < b → ∀ ν : ProbabilityMeasure (SpinConfiguration 1),
      IsErgodicGibbsState b ν → ‖magnetization ν‖ = spontaneousMagnetization 1 b)
    (β : ℝ) (hβ : 0 < β) (ν : ProbabilityMeasure (SpinConfiguration 1))
    (hν : IsErgodicGibbsState β ν) : ‖magnetization ν‖ = spontaneousMagnetization 1 β := by
  rcases le_or_gt β (criticalBeta 1) with he | he
  · exact (classification_one_iff hβ.le).mp (classify_one_of_le hβ.le he) ν hν
  · exact h β he ν hν

theorem phase_diagram_one_iff :
    (0 < criticalBeta 1 ∧
      ContinuousOn (spontaneousMagnetization 1) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization 1 β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization 1 β ↔ criticalBeta 1 < β) ∧
        ∃ phase : MagnetizationSphere 1 β → ProbabilityMeasure (SpinConfiguration 1),
          ClassifiesPhases β phase) ↔
    (∀ b : ℝ, criticalBeta 1 < b → ∀ ν : ProbabilityMeasure (SpinConfiguration 1),
      IsErgodicGibbsState b ν → ‖magnetization ν‖ = spontaneousMagnetization 1 b) ∧
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration 1) |
      IsErgodicGibbsState p.1.val p.2} := by
  constructor
  · rintro ⟨hc,ht,h⟩
    exact ⟨fun b hb => (classification_one_iff (hc.trans hb).le).mp
      (h b (hc.trans hb)).2.2,
      (closed_ergodic_iff_continuousOn (fun b hb => (h b hb).2.2)).mpr ht⟩
  · rintro ⟨he,hc⟩
    have hl := endpoint_length_of_ordered_input he
    exact ⟨Ising.criticalBeta_one_pos,continuousOn_of_closed_ergodic hl hc,
      fun b hb => ⟨spontaneousMagnetization_mem_Icc 1 b,spontaneousMagnetization_one_pos_iff hb,
        (classification_one_iff hb.le).mpr (hl b hb)⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

module

public import ONModel3D.StatisticalMechanics.Ising.Critical
import NonzeroQFT.TorusLowTemperatureActual

/-! The full temperature interval for spontaneous magnetization in the
one-component model, obtained by finite-box coupling comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.StatisticalMechanics.Ising
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (plusMagnetizationLimit tendsto_boxExpectation_plus_origin boxExteriorCoupling
    boxExteriorExponents boxExteriorExpectation_spin_eq boxExteriorNeighbor
    boxExpectation localSpin exists_positive_plusBoundaryMagnetization_of_dyadicTori)

theorem plus_origin_mono {β γ : ℝ} (hβ : 0 ≤ β) (hle : β ≤ γ) (r : ℕ) :
    boxExpectation r β .plus (fun η => localSpin .plus η 0) ≤
      boxExpectation r γ .plus (fun η => localSpin .plus η 0) := by
  let x : ↥(ConstructiveQFT.Model.Ising3D.ScalingLimit.box r) := ⟨0,origin_mem_box r⟩
  apply (le_abs_self _).trans
  have hc := ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.abs_expectation_le_of_abs_coupling_le
    Finset.univ (boxExteriorExponents r) (boxExteriorCoupling r β (fun _ => 1))
      (boxExteriorCoupling r γ (fun _ => 1)) (by
        intro e _
        unfold boxExteriorCoupling
        split
        · split <;> simp [abs_of_nonneg hβ, hle]
        · simp [abs_of_nonneg hβ, hle]) (Pi.single x 1)
  rw [← boxExteriorExpectation_spin_eq, ← boxExteriorExpectation_spin_eq] at hc
  exact hc

theorem monotoneOn_spontaneousMagnetization_one :
    MonotoneOn (spontaneousMagnetization 1) (Set.Ici 0) := by
  intro β hβ γ hγ hle
  rw [spontaneousMagnetization_eq_plus hβ, spontaneousMagnetization_eq_plus hγ]
  exact le_of_tendsto_of_tendsto (tendsto_boxExpectation_plus_origin hβ)
    (tendsto_boxExpectation_plus_origin hγ) (Eventually.of_forall (plus_origin_mono hβ hle))

theorem exists_ordered_one :
    ∃ β : ℝ, 0 < β ∧ 0 < spontaneousMagnetization 1 β := by
  obtain ⟨β,hβ,m,hm,ht⟩ := exists_positive_plusBoundaryMagnetization_of_dyadicTori
  have he := tendsto_nhds_unique ht (tendsto_boxExpectation_plus_origin hβ)
  have hp := hm.trans_eq he
  have hc := ConstructiveQFT.Model.Ising3D.ScalingLimit.criticalBeta_le_of_plusMagnetizationLimit_pos
    hβ hp
  have hpos := criticalBeta_one_pos
  rw [criticalBeta_one] at hpos
  exact ⟨β,hpos.trans_le hc,hp.trans_eq (spontaneousMagnetization_eq_plus hβ).symm⟩

/-- Every strictly supercritical temperature parameter is ordered, and the
critical parameter itself is disordered. -/
theorem spontaneousMagnetization_one_pos_iff {β : ℝ} (hβ : 0 < β) :
    0 < spontaneousMagnetization 1 β ↔ criticalBeta 1 < β := by
  constructor
  · intro hm
    refine (criticalBeta_le_of_pos hβ hm).lt_of_ne ?_
    rintro rfl
    exact hm.ne' spontaneousMagnetization_one_critical
  · intro h
    rw [criticalBeta_eq_sInf] at h
    obtain ⟨γ,⟨hγ,hm⟩,hle⟩ := exists_lt_of_csInf_lt
      (show {γ : ℝ | 0 < γ ∧ 0 < spontaneousMagnetization 1 γ}.Nonempty from exists_ordered_one) h
    exact hm.trans_le (monotoneOn_spontaneousMagnetization_one hγ.le hβ.le hle.le)

theorem continuousAt_spontaneousMagnetization_one_critical :
    ContinuousAt (spontaneousMagnetization 1) (criticalBeta 1) :=
  continuousAt_of_spontaneousMagnetization_zero spontaneousMagnetization_one_critical

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

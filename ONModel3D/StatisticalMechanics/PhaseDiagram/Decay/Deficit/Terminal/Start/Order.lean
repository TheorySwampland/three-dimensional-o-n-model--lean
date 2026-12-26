module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Block
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Cost

/-! Combining the mirrors without changing the class of allowed initial densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset MeasureTheory Ladder.Walk

open scoped Classical

variable {N : ℕ+} {S : Finset Site} {r R L : ℕ} {A δ s w : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Q : ↥S → SpinConfiguration N → ℝ}

/-- The density hypotheses are common to the component and combined
screens. Their low cumulant intervals start at zero in both cases. -/
def Allowed (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ) (R r : ℕ)
    (Q : ↥S → SpinConfiguration N → ℝ) (ζ h : SpinConfiguration N → ℝ) : Prop :=
  Measurable h ∧ (∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) ∧ 1/8 ≤ ∫ σ, h σ ∂ν.toMeasure ∧
    (∀ σ, h σ ≤ 2 * ζ σ) ∧ LowSmall (tilted ν.toMeasure h) Q 0 R r A

def Atom (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ) (L R r : ℕ) (p : ℤ)
    (Q : ↥S → SpinConfiguration N → ℝ) (δ : ℝ) (ζ : SpinConfiguration N → ℝ) : Prop :=
  Event ζ ∧ (∫ σ, (1 - ζ σ) ∂ν.toMeasure) ≤ Real.exp (-(r:ℝ)^δ) ∧
    ∀ h, Allowed ν A R r Q ζ h → Opening A L R r p Q (tilted ν.toMeasure h)
      (fun F => ∫ σ, ζ σ * F σ ∂ν.toMeasure)

def Valid (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ) (L R r : ℕ)
    (Q : ↥S → SpinConfiguration N → ℝ) (δ : ℝ) (ζ : SpinConfiguration N → ℝ) : Prop :=
  Event ζ ∧ (∫ σ, (1 - ζ σ) ∂ν.toMeasure) ≤ (r:ℝ)^(A+2) * Real.exp (-(r:ℝ)^δ) ∧
    ∀ h, Allowed ν A R r Q ζ h → ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
      Schatten.norm 4 (Cap.moment ν.toMeasure ζ
        (table A L R Q (tilted ν.toMeasure h) e (band S t u R))) ^ (1/2 : ℝ) ≤
          (r:ℝ) ^ (0.4 * (r:ℝ)) * u ^ (1/16 : ℝ)

theorem order {Q : ↥(slab s w R) → SpinConfiguration N → ℝ}
    (hQ : ∀ y, Tame ν.toMeasure (Q y)) (hA : 0 ≤ A) (hR : 1 ≤ R) (hr : Large A r)
    (ha : ∀ p : ↥(planes (slab s w R) A R r), ∃ ζ, Atom ν A L R r p.val Q δ ζ) :
    ∃ ζ, Valid ν A L R r Q δ ζ := by
  choose z hz using ha
  have he (p) := (hz p).1
  refine ⟨joint z, joint_event he, ?_, fun h hh e t u hu hu' => ?_⟩
  · refine (joint_loss he (fun p => (hz p).2.1)).trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (hr.count hA _) (by positivity)
  · have hp (p) : Allowed ν A R r Q (z p) h :=
      ⟨hh.1, hh.2.1, hh.2.2.1, fun σ => (hh.2.2.2.1 σ).trans
        (mul_le_mul_of_nonneg_left (joint_le he p σ) (by norm_num)), hh.2.2.2.2⟩
    exact (all_mirrors hA hR hr.one hQ he (fun p => (hz p).2.2 h (hp p)) e t u hu hu').trans
      (hr.price hA _ ((by positivity : 0 ≤ 1/(R:ℝ)).trans hu))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end

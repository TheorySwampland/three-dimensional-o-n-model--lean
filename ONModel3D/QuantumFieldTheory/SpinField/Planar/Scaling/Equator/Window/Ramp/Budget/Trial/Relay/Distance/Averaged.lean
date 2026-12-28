module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Centered

/-! Lift a bound on the small-box average to any surrounding local
reference by one-sided deletion and conditional contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale

variable {n r d p : ℕ} {o : Site} {A M : ℝ} {s : ℕ → ℝ}

/-- A bound on every ordinary position average inside the trial
box, measured under the local free law of the outer box. -/
def Averaged (i : Distance) (ν : State) (s : ℕ → ℝ) (p : ℕ) (A : ℝ) : Prop :=
  ∀ {r n d : ℕ}, 1 ≤ r → 2 * r ≤ n → 2 * n ≤ d → ∀ o : Site,
    (∫ σ, i.block ν r (move o (box d)) o n σ ^ p ∂(Collar.localLaw o d).toMeasure) ≤
      (A * s n / s r) ^ p

theorem averaged (i : Distance) (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hp : Even p) (hp' : p ≠ 0) (hA : 0 < A)
    (he : ∀ {r n : ℕ}, 1 ≤ r → 2 * r ≤ n → ∀ o : Site,
      (∫ σ, Spatial.average (i.field ν r) n o σ ^ p ∂(Spatial.reference n o).toMeasure) ≤
        (A * s n / s r) ^ p) :
    ∃ M : ℝ, 0 < M ∧ i.Averaged ν s p M := by
  obtain ⟨M,hM,hdom⟩ := Collar.local_domination ht
  refine ⟨M * A, mul_pos (zero_lt_one.trans_le hM) hA, ?_⟩
  intro r n d hr hn hd o
  have he' : FreeExterior (Collar.localLaw o d) (move o (box (128 * n))) :=
    FreeExterior.finite (cube_inside o (by omega)) XY.aligned
  rw [mul_assoc M, mul_div_assoc M]
  exact i.block_power hν hn (by omega) hd hp hp' hM
    (hdom _ o n (by omega) he') (he hr hn o)

theorem block_upper (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hd : n + r ≤ d) (o : Site) (σ : SpinConfiguration 2) :
    i.block ν r (move o (box d)) o n σ ≤ 2 := by
  have he (x) (hx : x ∈ move o (box n)) :
      i.score betaChi ν (move o (box d)) (move x (box r)) σ ≤ 2 :=
    i.score_upper (resamplesWindow_of_gibbs (free_isGibbs hν) _)
      (Prediction.move_inside ((Nat.add_le_add_right (Prediction.gap_le.mpr hx) r).trans hd)) σ
  have hp : 0 < ((move o (box n)).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨o, Prediction.gap_le.mp ((Prediction.gap_self _).le.trans (Nat.zero_le _))⟩)
  rw [block, div_le_iff₀ hp, mul_comm]
  exact (Finset.sum_le_card_nsmul _ _ _ he).trans_eq (nsmul_eq_mul _ _)

/-- The pointwise estimate is allowed to use one fixed full-lattice
reference at all centers. -/
def AtCenter (i : Distance) (ν : State) (p : ℕ) (A : ℝ) (rate : ℕ → ℕ → ℝ) : Prop :=
  ∀ (o : Site) (r d : ℕ), 1 ≤ r → 128 * r ≤ d →
    (∫ σ, i.score betaChi ν (move o (box d)) (move o (box r)) σ ^ p
      ∂(Collar.localLaw o d).toMeasure) ≤ (A * rate r d) ^ p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end

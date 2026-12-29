module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold.Merge

/-! The terminal bound for a displaced face, with one constant for all
rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Fold
open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

variable {P : Family (Panel K i.val)}

variable [Fintype K]

theorem moment_end (P : Family (Panel K i.val))
    (hν : Row β ν) (f : Observable) (v : Site) :
    moment ν (Family.value β (faceEnd P true) ν) (f * Family.value β (fixedGroup P) ν) v =
      ∫ σ, Family.value β (outside P v) ν σ * (f * Family.value β (tailGroup P) ν) σ ∂ν.toMeasure
          := by
  have he (σ : SpinConfiguration 2) :
      Family.value β (movedEnd P v) ν σ = QFTInfra.LatticeMaximalCorrelation.shift v
        (Family.value β (faceEnd P true) ν) σ := Move.word_move hν _ _ _
  unfold moment
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Pi.mul_apply, outside, fixedGroup, Family.value_join, he]
  ring

theorem terminal (ht : Current.BoundedTwist)
    (K : Type) [Fintype K] (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n k m, Scale n k m → ∀ (i : Fin 3) (P : Family (Panel K i.val)),
      Shape P L n k m → ∀ f, Test n f →
      ∀ v ∈ box (travel L*n), v i ≤ -(((2*L+8)*n : ℕ) : ℤ) →
        moment ν (Family.value β (faceEnd P true) ν) (f * Family.value β (fixedGroup P) ν) v ^ 2 ≤
          Real.exp (C * ((n : ℝ) / m)^2) * Family.mean β (merge P (plane k m)) ν f := by
  obtain ⟨C, hC, hc⟩ := Move.reflect_bound ht (K ⊕ K) (L + travel L) 2 8
  refine ⟨C, hC, ?_⟩
  intro β ν hν n k m a i P h f hf v hb hv
  have h₁ := h.outside_good a hb hv
  have h₂ := good_tail h.good
  have hl := h.outside_low a hv
  have hr := h.tail_high
  have hm : m ≤ n := by have := a.narrow; omega
  have hu := hc β ν hν n m a.wide hm _ _ h₁ _ (cubic_axis i) _ a.plane_le (.inr hl)
  rw [moment_end P hν, mean_merge]
  exact Family.cauchy hν hf h₁ h₂ (plane k m)
    (fun b x hx => (hl b x hx).trans (sub_le_self _ (by omega)))
    (fun b x hx => le_trans (le_add_of_nonneg_right (by omega)) (hr b x hx))
    (a.box_plane i) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
end

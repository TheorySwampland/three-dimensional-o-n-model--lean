module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Given
import Mathlib.Tactic

/-! Marginal density identities for finitely many observed sites under a vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open LeeYang (mean prior partition)
open Stiffness
open Stiffness.Markov (outer spins moment continuous_outer continuous_spins bridge cost load off rest vectors)
open LayerBridge.Capacity (splice)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {S A B U : Finset V} {x y : V} {D M : ℝ}

theorem exp_outer (hJ : ∀ x y, J x y = J y x) (S : Finset V) (σ : V → Spin N) :
    Real.exp (outer J H S σ) = moment J H S (fun _ => 1) σ := by
  rw [outer, Real.exp_add, Real.exp_log (LeeYang.partition_pos (continuous_spins _ _)),
    Predict.moment_one hJ, Predict.vacuum_one, Predict.energyOf_eq_spins]

theorem outer_congr (hJ : ∀ x y, J x y = J y x) {σ τ : V → Spin N}
    (he : ∀ x ∈ S, σ x = τ x) : outer J H S σ = outer J H S τ := by
  apply Real.exp_injective
  simp only [exp_outer hJ, moment, Predict.splice_congr he]

theorem outer_empty (hJ : ∀ x y, J x y = J y x) (σ : V → Spin N) :
    outer J H ∅ σ = Real.log (partition (spins J H)) := by
  apply Real.exp_injective
  rw [Real.exp_log (LeeYang.partition_pos (continuous_spins _ _)), exp_outer hJ, moment]
  simp only [one_mul, show ∀ η : V → Spin N, splice ∅ η σ = η by intros; ext; simp [splice]]
  rfl

theorem outer_test (hJ : ∀ x y, J x y = J y x) (U : Finset V) {F : (V → Spin N) → ℝ}
    (hc : Continuous F) (hd : ∀ η σ, F (splice U η σ) = F σ) :
    (∫ σ, F σ * Real.exp (spins J H σ) ∂prior V N) =
      ∫ σ, F σ * Real.exp (outer J H U σ) ∂prior V N := by
  rw [← Markov.integral_moment J H U hc]
  simp only [exp_outer hJ, moment, hd, one_mul, integral_const_mul]

theorem outer_integral (hJ : ∀ x y, J x y = J y x) (U : Finset V) :
    (∫ σ, Real.exp (outer J H U σ) ∂prior V N) = partition (spins J H) := by
  simpa only [one_mul, LeeYang.partition] using
    (outer_test (H := H) (F := fun _ => 1) hJ U continuous_const (fun _ _ => rfl)).symm

theorem integrate_outer (hJ : ∀ x y, J x y = J y x) (hs : S ⊆ U) (ξ : V → Spin N) :
    (∫ η, Real.exp (outer J H U (splice S η ξ)) ∂prior V N) = Real.exp (outer J H S ξ) := by
  rw [exp_outer hJ S, moment]
  simpa only [one_mul] using (Markov.integral_outer hJ hs ξ (g := fun _ => 1) continuous_const
    (fun _ _ => rfl) (h := H)).symm

theorem continuous_part (J : V → V → ℝ) (H : V → SpinSpace N) (S U : Finset V)
    (σ : V → Spin N) : Continuous (fun η => Real.exp (outer J H U (splice S η σ))) :=
  ((continuous_outer J H U).comp
    ((Markov.continuous_splice S).comp (continuous_id.prodMk continuous_const))).rexp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end

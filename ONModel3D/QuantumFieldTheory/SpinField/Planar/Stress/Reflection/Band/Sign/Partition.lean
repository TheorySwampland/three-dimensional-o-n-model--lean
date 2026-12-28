module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Color

/-! # Transferring the mixed two-point bound to one open connection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Sign.Partition
open Classical

variable {Ω S T : Finset Site} {p : Node Ω → ℝ} {a b : ↥Ω}

theorem sum_empty (M : Model Ω S T) (hp : Legal S T p) :
    sum M p [] =
      ∫ u, (reduced M hp).partition (common S T p) u ∂reference 2 Ω := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (graph M).partition ((graph M).rates (rate M) (input S T p u)) [] = _
  rw [Band.Sign.Partition.empty, ← color_free]
  refine Finset.sum_congr ?_ fun τ _ => factor_eq M hp u τ
  ext τ
  simp only [Finset.mem_univ]

theorem sum_one (M : Model Ω S T) (hp : Legal S T p) (i : Fin 2)
    (ha : a.val ∈ S) (hb : b.val ∈ T) :
    sum M p [((i,a), (i,b))] =
      ∫ u, (reduced M hp).partition (common S T p) u *
        (reduced M hp).pair (common S T p) i a b u ∂reference 2 Ω := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (graph M).partition ((graph M).rates (rate M) (input S T p u))
    [((i,a),(i,b))] = (reduced M hp).partition (common S T p) u *
      (reduced M hp).pair (common S T p) i a b u
  rw [Band.Sign.Partition.one, ← color_pair _ _ _ i ha hb]
  refine Finset.sum_congr ?_ fun τ _ =>
    congrArg (· * (sign (τ (i,a)) * sign (τ (i,b)))) (factor_eq M hp u τ)
  ext τ
  simp only [Finset.mem_univ]

theorem sum_pair {δ : ℝ} (h : OnePair Ω S T δ)
    (M : Model Ω S T) {p : Node Ω → ℝ} (hp : Legal S T p)
    (i : Fin 2) {a b : ↥Ω} (ha : a.val ∈ S) (hb : b.val ∈ T) :
    sum M p [((i,a),(i,b))] ≤ δ * sum M p [] := by
  rw [sum_one M hp i ha hb, sum_empty M hp]
  exact h _ _ (common_bound hp) i a b ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end

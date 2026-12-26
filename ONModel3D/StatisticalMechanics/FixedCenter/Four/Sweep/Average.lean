module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Chance

/-! Arithmetic for averages over a uniformly chosen site, the independent
coins and the spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ} {H : (Vertex T → Spin N) → ℝ}
  {P : Plan T R} {F G : Table T R N}

theorem avg_add (P : Plan T R) (hH : Continuous H)
    (hF : ∀ i ω, Tame (F i ω)) (hG : ∀ i ω, Tame (G i ω)) :
    avg H P (fun i ω σ => F i ω σ + G i ω σ) = avg H P F + avg H P G := by
  simp only [avg, Variance.mean_tame_add hH (hF _ _) (hG _ _), mul_add, Finset.sum_add_distrib]

theorem avg_const_mul (H : (Vertex T → Spin N) → ℝ) (P : Plan T R)
    (c : ℝ) (F : Table T R N) :
    avg H P (fun i ω σ => c * F i ω σ) = c * avg H P F := by
  simp only [avg, LayerBridge.Capacity.mean_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring

theorem avg_mono (hH : Continuous H) (hP : P.Valid)
    (hF : ∀ i ω, Tame (F i ω)) (hG : ∀ i ω, Tame (G i ω))
    (h : ∀ i ω σ, F i ω σ ≤ G i ω σ) : avg H P F ≤ avg H P G := by
  unfold avg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (Variance.mean_tame_mono hH (hF i ω) (hG i ω) (h i ω)) ?_) (by positivity)
  exact pathMass_nonneg (fun r => (hP.1 r).le) hP.2.1 ω

theorem avg_const [Nonempty T] (P : Plan T R) (hH : Continuous H) (c : ℝ) :
    avg H P (fun _ _ _ => c) = c := by
  simp only [avg, LayerBridge.Capacity.mean_const hH, ← Finset.sum_mul, sum_pathMass, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity : (Fintype.card T : ℝ) ≠ 0) c

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end

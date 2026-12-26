module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Orbit

/-! The averaged test is independent of the representative of the first direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge

open Filter MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace Topology

variable {N L : ℕ+}

variable (F : Layer N L × Layer N L → ℝ) {z : Layer N L × Layer N L}

theorem mean_zero_iff (g : GroupO N) (s : Layer N L) :
    layerMean (turn L g s) = 0 ↔ layerMean s = 0 := by
  rw [mean_turn, map_eq_zero_iff _ (orthogonal g).injective]

theorem average_zero (hz : layerMean z.1 = 0) : average F z = 0 := by
  simp only [average, test, pairTurn, mean_zero_iff, hz, ite_true, integral_zero]

theorem average_adjust (hz : layerMean z.1 ≠ 0) :
    average F z =
      ∫ h : H N, F (pairTurn (h.val * adjust (normal z.1)) z) ∂haar (H N) := by
  unfold average
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only
  have hn : layerMean (pairTurn h.val z).1 ≠ 0 := (mean_zero_iff h.val z.1).not.mpr hz
  rw [test, ite_eq_right hn, ← pairTurn_mul,
    show normal (pairTurn h.val z).1 = act h.val (normal z.1) from normal_turn _ hz,
    adjust_move]

theorem coset (z : Layer N L × Layer N L) {g k : GroupO N} {x : Spin N}
    (hg : act g x = north N) (hk : act k x = north N) :
    (∫ h : H N, F (pairTurn (h.val * g) z) ∂haar (H N)) =
      ∫ h : H N, F (pairTurn (h.val * k) z) ∂haar (H N) := by
  have hu : g * k⁻¹ ∈ H N := by
    rw [stabilizer, ← act_north, act_mul]
    have hv : act k⁻¹ (north N) = x := by rw [← hk, ← act_mul, inv_mul_cancel, act_one]
    rw [hv, hg]
  let u : H N := ⟨_,hu⟩
  rw [← integral_mul_right_eq_self (fun h : H N => F (pairTurn (h.val * k) z)) u]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  change _ = F (pairTurn (h.val * (g * k⁻¹) * k) z)
  rw [mul_assoc, inv_mul_cancel_right]

theorem average_turn (g : GroupO N) (z : Layer N L × Layer N L) :
    average F (pairTurn g z) = average F z := by
  by_cases hz : layerMean z.1 = 0
  · have he : layerMean (pairTurn g z).1 = 0 := (mean_zero_iff g z.1).mpr hz
    rw [average_zero F he, average_zero F hz]
  have hn : layerMean (pairTurn g z).1 ≠ 0 := (mean_zero_iff g z.1).not.mpr hz
  have hg : act (adjust (normal (pairTurn g z).1) * g) (normal z.1) = north N := by
    rw [act_mul, ← normal_turn _ hz]
    exact adjust_spec _
  rw [average_adjust F hn, average_adjust F hz]
  simp only [← pairTurn_mul, mul_assoc]
  exact coset F z hg (adjust_spec _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Gauge
end

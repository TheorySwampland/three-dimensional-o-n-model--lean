module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Window

/-! Convergence of local two-point readouts for every fixed time lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

theorem pair_limit (hβ : 0 ≤ β) (hm : 0 < m)
    {F : Layer N L × Layer N L → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ+ => ∫ σ, F (Periodic.read m σ) ∂Periodic.law N L β n.val)
      atTop (𝓝 (∫ z, F z ∂pair N L β m)) := by
  rw [Stationary.integral_pair]
  refine window_limit N L hβ hm
    (closing_limit (Facing.independent N L β) β (continuous_P N L β m) hF
      (u := fun z : Layer N L × Layer N L => z) continuous_id) ?_
  intro n k hn
  rw [Periodic.integral_stationary hβ hm (Nat.succ_pos k) hn hF.measurable, ← integral_div]
  refine integral_congr_ae <| ae_of_all _ fun z => ?_
  dsimp only [Periodic.stationaryDensity]
  rw [← hn, ← mul_div_assoc, mul_comm (F z)]

theorem single_limit (hβ : 0 ≤ β) {f : Layer N L → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ+ => ∫ σ, f (Periodic.slice 0 σ) ∂Periodic.law N L β n.val)
      atTop (𝓝 (∫ s, f s ∂law N L β)) := by
  rw [← integral_fst β Nat.one_pos hf.measurable]
  exact pair_limit hβ Nat.one_pos (F := fun z => f z.1) (hf.comp continuous_fst)

theorem corr_limit (N L : ℕ+) (hβ : 0 ≤ β) (x : Square L) (m : ℕ) :
    Tendsto (fun n : ℕ+ => ∫ σ, ⟪(Periodic.slice 0 σ 0).val,
        (Periodic.slice (m : ZMod n.val) σ x).val⟫_ℝ ∂Periodic.law N L β n.val) atTop
      (𝓝 (corr N L β x m)) := by
  have hs (y : Square L) : Continuous (fun s : Layer N L => (s y).val) :=
    continuous_subtypeVal.comp (continuous_apply y)
  cases m with
  | zero =>
    simp only [corr,Nat.cast_zero]
    exact single_limit hβ ((hs 0).inner (𝕜 := ℝ) (hs x))
  | succ m =>
    rw [corr,ite_eq_right (Nat.succ_ne_zero m)]
    exact pair_limit hβ (Nat.succ_pos m)
      (F := fun z => ⟪(z.1 0).val, (z.2 x).val⟫_ℝ)
      (((hs 0).comp continuous_fst).inner ((hs x).comp continuous_snd))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

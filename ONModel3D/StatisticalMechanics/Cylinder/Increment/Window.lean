module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Limit
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Periodic

/-! Removal of the closing bridge in the large-period limit. -/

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

theorem length_atTop (m : ℕ) : Tendsto (fun n : ℕ+ => n.val-m-1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (⟨b+m+1, by omega⟩ : ℕ+)] with n hn
  change b+m+1 ≤ n.val at hn
  omega

theorem window_limit (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m)
    {f : ℕ+ → ℝ} {g : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 c))
    (he : ∀ (n : ℕ+) (k : ℕ), n.val = m+(k+1) →
      f n = g k / Spectral.theta N L β (Vacuum.lead N L β) n.val) :
    Tendsto f atTop (𝓝 c) := by
  have ht := bridge_limit β (N := N) (L := L) (m := m)
    (F := fun _ => 1) continuous_const
  rw [path_one] at ht
  have h := (hg.div ht one_ne_zero).comp (length_atTop m)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (⟨m+1, by omega⟩ : ℕ+)] with n hn
  change m+1 ≤ n.val at hn
  have hq : n.val = m+(n.val-m-1+1) := by omega
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [he n _ hq,bridge_one N L hβ hm (Nat.succ_pos _),← hq]

theorem path_limit (L : ℕ+) (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m)
    {F : (Fin (m+1) → Layer N L) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ+ => ∫ σ, F (fun i => Periodic.slice (i.val : ZMod n.val) σ)
      ∂Periodic.law N L β n.val) atTop (𝓝 (path β m F)) := by
  refine window_limit N L hβ hm (bridge_limit β hF) ?_
  exact fun _ k hn => periodic_bridge hβ hm (Nat.succ_pos k) hn hF

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

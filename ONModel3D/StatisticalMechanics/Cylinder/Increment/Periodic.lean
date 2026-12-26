module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Ring

/-! Finite periodic windows are vacuum bridges divided by the heat trace. -/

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

theorem initial_layers (h : m ≤ n) (σ : Periodic.T (n+1) L → Spin N) :
    initial h (Periodic.layers σ) =
      fun i : Fin (m+1) => Periodic.slice (i.val : ZMod (n+1)) σ := by
  funext i
  exact congrArg (fun j : Fin (n+1) => Periodic.slice (n := n+1) j σ)
    (Fin.natCast_eq_mk (i.isLt.trans_le (Nat.succ_le_succ h))).symm

theorem periodic_bridge [NeZero n] (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) (hn : n = m+k)
    {F : (Fin (m+1) → Layer N L) → ℝ} (hF : Continuous F) :
    (∫ σ, F (fun i => Periodic.slice (i.val : ZMod n) σ) ∂Periodic.law N L β n) =
      bridge β m k F / Spectral.theta N L β (Vacuum.lead N L β) n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  subst n
  have h : m ≤ m+l := Nat.le_add_right m l
  have he := periodic_ring hβ (by omega : 0 < m+l) (F ∘ initial h)
  rw [bridge_contract β h Nat.one_pos hF, Nat.add_sub_cancel_left] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae <| ae_of_all _ fun σ => ?_
  exact congrArg F (initial_layers h σ).symm

theorem bridge_one (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k) :
    bridge (N := N) (L := L) β m k (fun _ => 1) =
      Spectral.theta N L β (Vacuum.lead N L β) (m+k) := by
  have : NeZero (m+k) := ⟨by omega⟩
  have he := periodic_bridge (N := N) (L := L) hβ hm hk rfl
    (F := fun _ => 1) continuous_const
  have ht : 0 < Spectral.theta N L β (Vacuum.lead N L β) (m+k) :=
    div_pos (Periodic.partition_pos N L hβ (by omega)) (pow_pos (Vacuum.lead_pos N L β) _)
  rw [integral_const,probReal_univ,one_smul,eq_div_iff ht.ne',one_mul] at he
  exact he.symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end

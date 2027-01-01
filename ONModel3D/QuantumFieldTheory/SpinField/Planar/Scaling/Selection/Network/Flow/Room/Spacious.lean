module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Prepare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A facing pair can have just one tiny leg at the origin. Select the soft scale after the period and template unit to cover that case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

structure SpaceFor (F : Frame κ) (N : Tuning κ) (K : ℝ) : Prop where
  allowance : Allowance F N K
  span : 4 * F.period^N.margin * F.period^N.hollow ≤ extent F N * F.ends.unit.val

abbrev Spacious (F : Frame κ) (N : Tuning κ) (K : ℝ) : Prop :=
  SpaceFor (geometry F) (dimensions N) K

theorem Spacious.ample (h : Spacious F N K) : Ample F N K := h.allowance

theorem Spacious.size (h : Spacious F N K) :
    4 * F.period^N.margin * F.period^N.hollow ≤ extent F N * F.ends.unit.val :=
  h.span

theorem Spacious.transfer (h : Spacious F N K) (hK : 0 ≤ K)
    (normal : Fin 2 → κ → ℝ) (vacuum : κ → ℝ) :
    Spacious { F with bound := K, bound_nonneg := hK }
      { N with normal := normal, vacuum := vacuum } K := h

theorem prepareWide_from (F : Frame κ) (H : ℕ) :
    ∃ N : Tuning κ, H ≤ N.hollow ∧ N.finer ≠ 0 ∧ F.Soft N ∧
      ∀ᶠ K : ℝ in atTop, Spacious F N K := by
  obtain ⟨N,hh,hf,hs,h⟩ := margins F H
  have ht := tendsto_pow_atTop_atTop_of_one_lt F.period_gt
  obtain ⟨n,hn,hw⟩ := ((eventually_ge_atTop N.soft).and
    (ht.eventually_ge_atTop (F.period^N.margin * F.period^N.hollow / F.ends.unit.val))).exists
  let T : Tuning κ := { N with soft := n }
  have hp := pow_le_pow_right₀ F.period_gt.le hn
  refine ⟨T,hh,hf,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos F.period_pos N.soft) hp)
      (sq_nonneg F.protect)).trans_lt hs
  have hd : 4 * F.period^T.margin * F.period^T.hollow ≤ extent F T * F.ends.unit.val := by
    rw [mul_assoc]
    have hm := (div_le_iff₀ F.ends.unit.property).mp hw
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans
      ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (extent_soft F T) F.ends.unit.property.le))
  filter_upwards [rates (geometry F) (dimensions T) (capSize (geometry F))] with K hK
  exact ⟨⟨⟨h.core,h.shell,h.margin,h.pair,h.fine,h.finer,h.soft.trans hp,h.grid⟩,hK⟩,hd⟩

theorem prepareWide (F : Frame κ) :
    ∃ N : Tuning κ, N.finer ≠ 0 ∧ F.Soft N ∧ ∀ᶠ K : ℝ in atTop, Spacious F N K := by
  obtain ⟨N,_,hn,hs,h⟩ := prepareWide_from F 0
  exact ⟨N,hn,hs,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end

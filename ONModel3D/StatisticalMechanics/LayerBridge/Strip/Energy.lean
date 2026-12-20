module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Ramp
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Area
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Quotient
import Mathlib.Tactic.FieldSimp

/-! The cost of one linear interpolation across a thickened layer on
the lattice and its periodic image, os/vector/bridge.md, lines 40–44
and 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open LayerChain PhaseDiagram

variable (k : Fin 3) (t : ℤ) {L s w : ℕ}

theorem ramp_energy (hw : 0 < w) (hs : s ≤ 3*w) (hL : s+w ≤ L) :
    (∑ e ∈ incidentBonds (slab k L t (s+w)),
      (ramp k L t s w e.1 - ramp k L t s w (target e))^2) ≤
        288 * ((face k L).card : ℝ) / w := by
  have hc : (incidentBonds (slab k L t (s+w))).card ≤ 288 * w * (face k L).card :=
    (incident_slab_le_of_pos k t hL (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  have hw' : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  calc
    _ ≤ ∑ _e ∈ incidentBonds (slab k L t (s+w)), (1 / (w : ℝ))^2 :=
      Finset.sum_le_sum fun e _ => sq_le_sq.mpr
        ((ramp_step k L t s hw e).trans (le_abs_self _))
    _ ≤ (288 * (w : ℝ) * (face k L).card) * (1 / (w : ℝ))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = _ := by field_simp

theorem exists_ramp {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T]
    {p : Site →+ T} (hw : 0 < w) (hs : s ≤ 3*w) (hL : s+w ≤ L)
    (hp : Set.InjOn p (neighborhood (slab k L t (s+w)) : Set Site)) :
    ∃ g : T → ℝ, (∀ x ∈ (slab k L t s).image p, g x = 1) ∧
      (∀ x ∉ (slab k L t (s+w)).image p, g x = 0) ∧
      (∑ e : T × Fin 3, (g e.1 - g (torusTarget p e))^2) ≤
        288 * ((face k L).card : ℝ) / w := by
  obtain ⟨g, hg, hz, he⟩ := lift_energy hp (ramp k L t s w) (fun _ hx => ramp_zero hw hx)
  refine ⟨g, ?_, hz, he.trans_le (ramp_energy k t hw hs hL)⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hi := slab_mono k L t (Nat.le_add_right s w) hy
  exact (hg y (subset_neighborhood _ hi)).trans (ramp_one hw hy)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end

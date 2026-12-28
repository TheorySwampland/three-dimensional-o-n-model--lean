module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select a single constant for the moment and interaction estimates.
Only the diagonal and the new trial mean require a step-dependent power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale
open Grid (separation)
open NonGaussian.Threshold (axial axial_nonneg)
open Trial.Magnetic (Tag)

def cost (E C K : ℝ) :=
  max (max K (max (constant C) (constant C^2)))
    (max (E^2 * C) (max (E^2*C*(C^2*32^2)) (E^2*C*(C^2*2048^2))))

section

variable (E C K : ℝ)

theorem cost_K : K ≤ cost E C K :=
  (le_max_left ..).trans (le_max_left ..)

theorem cost_diagonal : constant C ≤ cost E C K :=
  (le_max_left ..).trans ((le_max_right ..).trans (le_max_left ..))

theorem cost_pair : constant C^2 ≤ cost E C K :=
  (le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))

theorem cost_white : E^2*C ≤ cost E C K :=
  (le_max_left ..).trans (le_max_right ..)

theorem cost_trial : E^2*C*(C^2*32^2) ≤ cost E C K :=
  (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

theorem cost_wall : E^2*C*(C^2*2048^2) ≤ cost E C K :=
  (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))

end

variable {ν : State} {R : ℕ} {N U P : ℝ} {t : Grid ν R N} {W : Finset Site}

theorem common (α : ℝ) : separation α / 8 = margin α / 512 := by
  unfold separation
  ring

theorem slower (t : Grid ν R N) : N^(-separation t.α) ≤ N^(-(margin t.α / 512)) := by
  apply Real.rpow_le_rpow_of_exponent_le t.size.one
  unfold separation
  linarith only [margin_pos t.stop.pos]

theorem omega_square (t : Grid ν R N) :
    omega t.α (step t.J) N ^ 2 = N^(-(sigma t.α (step t.J)/2)) := by
  rw [Scale.omega,← Real.rpow_mul_natCast t.size.base.le]
  push_cast
  ring_nf

theorem fees (p : t.Prepared U P) (q : t.Visit W) :
    t.boundaryFee q.ω q.z q.i q.b ≤ N^(-(margin t.α/512)) ∧
    t.pairFee q.ω q.z q.i q.b ≤ N^(-(margin t.α/512)) := by
  have hh := p.past q.ω q.i q.active q.z q.sparse q.b (mem_inter.mpr ⟨q.selected,q.alive⟩)
  rw [common] at hh
  exact ⟨(le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)).trans hh,
    (le_add_of_nonneg_left (sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (axial_nonneg t.resolution.growth.free _))).trans hh⟩

theorem old_weight (p : t.Prepared U P) (q : t.Visit W) :
    (∑ j ∈ q.interior, j.2.2^2 * axial ν (t.extent q.i)) ≤ 1 :=
  (weight q.recorded _).trans (p.old_extent q.active q.sparse
    (mem_inter.mpr ⟨q.selected,q.alive⟩))

theorem old_mean_rate (p : t.Prepared U P) (q : t.Visit W) (E K : ℝ) :
    (∑ j ∈ q.interior, selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial j ^ 2) ≤
      cost E t.C K * N^(-(margin t.α / 512)) := by
  have hh := p.old_reopen q.active q.sparse (mem_inter.mpr ⟨q.selected,q.alive⟩)
  have hc := t.resolution.growth.constant_pos
  have hn := t.size.base
  rw [common] at hh
  refine (old_mean q E).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_wall E t.C K) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end

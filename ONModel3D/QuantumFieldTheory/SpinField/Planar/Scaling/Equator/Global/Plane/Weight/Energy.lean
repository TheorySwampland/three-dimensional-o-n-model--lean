module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Angle.Rotation
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotating a single spin changes only incident bonds. This argument
also covers sites on the boundary of the free cube, with zero exterior
vectors in the Boltzmann weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open Stiffness.Decouple
open scoped InnerProductSpace
open Angle (turn step step_pos)

def factor (β : ℝ) := 24*π*|β|

def energy (E : Finset (Site × Fin 3)) (f : Site → SpinSpace 2) :=
  ∑ e ∈ E, ⟪f e.1,f (target e)⟫_ℝ

variable {x : Site} {t : ℝ} {f g : Site → SpinSpace 2}

structure Change (x : Site) (t : ℝ) (f g : Site → SpinSpace 2) : Prop where
  left : ∀ y, ‖f y‖ ≤ 1
  right : ∀ y, ‖g y‖ ≤ 1
  same : ∀ y, y ≠ x → f y = g y
  distance : ∀ y, ‖f y - g y‖ ≤ 2*π*|t|

theorem Change.bond (h : Change x t f g) (a b : Site) :
    |⟪f a,f b⟫_ℝ - ⟪g a,g b⟫_ℝ| ≤ 4*π*|t| := by
  have h₁ := (abs_real_inner_le_norm (f a - g a) (f b)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (h.left b)).trans (h.distance a))
  have h₂ := (abs_real_inner_le_norm (g a) (f b - g b)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (h.right a)).trans (h.distance b))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  refine (abs_sub_le _ ⟪g a,f b⟫_ℝ _).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem Change.total (h : Change x t f g) (E : Finset (Site × Fin 3)) :
    |energy E f - energy E g| ≤ 24*π*|t| := by
  let D := E ∩ incidentBonds {x}
  have hc : (D.card:ℝ) ≤ 6 := by
    exact_mod_cast (Finset.card_le_card (show D ⊆ incidentBonds {x} from
      Finset.inter_subset_right)).trans (card_incident_singleton x)
  have hh (e : Site × Fin 3) (he : e ∈ E) (hn : e ∉ D) :
      ⟪f e.1,f (target e)⟫_ℝ - ⟪g e.1,g (target e)⟫_ℝ = 0 := by
    have hv : e ∉ incidentBonds {x} := fun hu => hn (Finset.mem_inter.mpr ⟨he,hu⟩)
    simp only [mem_incident,Finset.mem_singleton,not_or] at hv
    rw [h.same _ hv.1,h.same _ hv.2,sub_self]
  rw [energy,energy,← Finset.sum_sub_distrib,
    ← Finset.sum_subset (show D ⊆ E from Finset.inter_subset_left) hh]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun e _ => h.bond e.1 (target e))).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem Change.compare (h : Change x t f g) (β : ℝ) (E : Finset (Site × Fin 3)) :
    exp (β * energy E f) ≤ exp (factor β * |t|) * exp (β * energy E g) := by
  rw [← exp_add,exp_le_exp,← sub_le_iff_le_add,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h.total E) (abs_nonneg β)).trans_eq (by unfold factor; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Weight
end

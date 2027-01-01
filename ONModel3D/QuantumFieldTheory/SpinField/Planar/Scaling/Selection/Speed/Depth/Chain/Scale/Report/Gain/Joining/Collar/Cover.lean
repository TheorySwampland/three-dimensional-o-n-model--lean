module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Room
import Mathlib.Tactic.Linarith

/-! Both closed endpoints fit eventually, and every compact
subset of the open band is read on all sufficiently fine grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Letter.Packet.Field.Annulus (within beyond band)
open Division (Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

def inner (R : ℝ) (n : ℕ) : Set Site := box (edge R n)
def outer (R : ℝ) (n : ℕ) : Set Site := (box (edge R n) : Set Site)ᶜ

theorem inner_covers (hR : 0 < R) : Covers (inner R) (within 0 R) := by
  intro K _ hk
  filter_upwards [room hR] with n hn i hi
  have h : ρ (Division.center n i) ≤ R/2 := by
    simpa only [within,Set.mem_ofPred_eq,sub_zero,Stress.Geometry.interaction_radius] using hk hi
  apply Critical.Cut.box_subset (show 8*unit R n ≤ edge R n by unfold edge; omega)
  apply box_of_radius
  rw [← scaled n]
  exact (mul_le_mul_of_nonneg_right h (mesh_pos n).le).trans
    ((le_add_of_nonneg_right zero_le_one).trans hn.1)

theorem outer_covers (hR : 0 < R) : Covers (outer R) (beyond 0 R) := by
  intro K _ hk
  filter_upwards [room hR] with n hn i hi
  have h : R ≤ ρ (Division.center n i) := by
    simpa only [beyond,Set.mem_ofPred_eq,sub_zero,Stress.Geometry.interaction_radius] using hk hi
  intro he
  have hh := mul_le_mul_of_nonneg_right h (mesh_pos n).le
  rw [scaled] at hh
  exact (not_lt_of_ge (hh.trans (diagonal he))) ((lt_add_one _).trans hn.2)

theorem middle_covers (R : ℝ) : Covers (fun n => annulus R n) (band 0 R) := by
  intro K hK h
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  have hh {x : Point 2} (hx : x ∈ K) : R/2 < ρ x ∧ ρ x < R := by
    simpa only [band,Set.mem_ofPred_eq,sub_zero,Stress.Geometry.interaction_radius] using h hx
  obtain ⟨x,hx,hl⟩ := hK.exists_isMinOn hne Stress.Geometry.continuous_radius.continuousOn
  obtain ⟨y,hy,hu⟩ := hK.exists_isMaxOn hne Stress.Geometry.continuous_radius.continuousOn
  have ha := mesh_limit.const_mul_atTop (sub_pos.mpr (hh hx).1)
  have hb := mesh_limit.const_mul_atTop (sub_pos.mpr (hh hy).2)
  filter_upwards [ha.eventually (eventually_gt_atTop 1),hb.eventually (eventually_gt_atTop 1)]
    with n hn hm i hi
  have h₁ := mul_le_mul_of_nonneg_right (hl hi) (mesh_pos n).le
  have h₂ := mul_le_mul_of_nonneg_right (hu hi) (mesh_pos n).le
  apply annulus_mem.mpr
  rw [← scaled n]
  exact ⟨by linarith only [hn,h₁],by linarith only [hm,h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Resolve each coarse spherical level with three additional period subdivisions, paying a fixed lattice multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center center_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Recovery.Letter.Bump (mesh)
open Projection.Registration
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {V : Finset Site} {N n : ℕ}

variable {β H ℓ : ℕ}

theorem restored_resolution (hβ : _root_.Odd β) :
    (β:ℝ)^3 * (Recovery.Letter.Bump.mesh (refineAt H β 3)).val = (Recovery.Letter.Bump.mesh H).val := by
  change (β:ℝ)^3 * (width (refineAt H β 3):ℝ)⁻¹ = (width H:ℝ)⁻¹
  have h₀ : 0 < (β:ℝ) := by
    obtain ⟨j,hj⟩ := hβ
    exact Nat.cast_pos.mpr (by omega)
  rw [width_refine H hβ,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (pow_pos h₀ _).ne',one_mul]

theorem coarse (hβ : _root_.Odd β) (hf : 2 ≤ β) (hr : M.radius = 24) :
    2*(1/(resolution H:ℝ)) + (Recovery.Letter.Bump.mesh (refineAt H β 3)).val ≤ M.radius*(1/(resolution H:ℝ)) := by
  have hp : 0 < (Recovery.Letter.Bump.mesh (refineAt H β 3)).val :=
    (Recovery.Letter.Bump.mesh (refineAt H β 3)).property
  have h₀ : (8:ℝ) ≤ (β:ℝ)^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num]
    exact pow_le_pow_left₀ zero_le_two (Nat.ofNat_le_cast.mpr hf : (2:ℝ) ≤ β) 3
  rw [hr]
  linarith only [hp,restored_resolution (H := H) hβ,resolution_step H,
    mul_le_mul_of_nonneg_right h₀ hp.le]

theorem multiplicity (hβ : _root_.Odd β) (hV : V ⊆ box (refineAt H β 3)) (hb : b < 1/2)
    (h : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := refineAt H β 3) ⟨x.val,hV x.property⟩‖ +
      (Recovery.Letter.Bump.mesh (refineAt H β 3)).val/2 ≤ b) (y : Atlas.Cell (resolution H)) :
    (V.filter fun i => assign (resolution_pos H) (refineAt H β 3) i = y).card ≤
      (box (β^3)).card := by
  refine fiber (resolution_pos H) hV hb h ?_ y
  rw [Nat.cast_pow,restored_resolution hβ,← resolution_step]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem dilation (hβ : _root_.Odd β) (hp : F.period = β) (hℓ : 3 ≤ F.long*ℓ) :
    16*(1/(resolution H:ℝ)) ≤ (Precision.Visit.dilation F ℓ (refineAt H β 3)).val := by
  have hs : (Slot.scale F ℓ).val ≤ ((β:ℝ)^3)⁻¹ := by
    rw [Slot.scale_lattice,zpow_neg,zpow_natCast,hp]
    have hr : 1 < (β:ℝ) := hp ▸ F.period_gt
    exact inv_anti₀ (pow_pos (zero_lt_one.trans hr) _) (pow_le_pow_right₀ hr.le hℓ)
  have ht : (β:ℝ)^3 * (Slot.scale F ℓ).val ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    exact mul_inv_cancel₀ (by rw [← hp]; exact (pow_pos F.period_pos _).ne')
  change _ ≤ (Recovery.Letter.Bump.mesh (refineAt H β 3)).val/(Slot.scale F ℓ).val
  rw [le_div_iff₀ (Slot.scale F ℓ).property]
  have hh : 16*(1/(resolution H:ℝ)) ≤ (Recovery.Letter.Bump.mesh H).val := by
    rw [← resolution_step]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine (mul_le_mul_of_nonneg_right hh (Slot.scale F ℓ).property.le).trans ?_
  rw [← restored_resolution hβ,mul_right_comm]
  exact mul_le_of_le_one_left (Recovery.Letter.Bump.mesh (refineAt H β 3)).property.le ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Margin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Fix the deletion constant before choosing the radius or the resolution. The extra margin covers the shifted grid and the first occupied collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

theorem width_room {χ : Atlas.Resolution} {H : ℕ}
    (hβ : _root_.Odd β) (hN : χ.N = resolution H) (hb : _root_.Odd χ.b) (k : ℕ) :
    60*(1/((χ.width k):ℝ)) < (β:ℝ)^3*(μ₀ (fineAt χ H β k)).val := by
  rw [exact_grid hN hb,fineAt,restored_resolution hβ,← resolution_step]
  have hn := resolution_pos (refineAt H χ.b k)
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

theorem clearance (hU : 0 < U) (hk : δ₀ + (β:ℝ)^3 ≤ K)
    (ht : 60*(1/(n:ℝ)) < (β:ℝ)^3*(μ₀ N).val)
    {x : Point 2} (hx : x ∈ district m R z N K) :
    δ₀ * ρ₀ + 60*(1/(n:ℝ)) < ‖x - anchor z N‖ := by
  let t := Square.size (m+R+1)
  have hn : 0 < (width N:ℝ) := Nat.cast_pos.mpr (width_pos N)
  have h₀ : Inversion.ratio m t ≤ width t := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (width_pos _)))
  have he : (width N:ℝ) • (x - anchor z N) = (width N:ℝ) • x - embed z := by
    rw [anchor,smul_sub,smul_inv_smul₀ hn.ne']
  change (K:ℝ) * width t ≤ ‖(width N:ℝ) • x - embed z‖ at hx
  rw [← he,norm_smul_of_nonneg hn.le] at hx
  have hu := (inv_mul_le_iff₀ hn).mpr hx
  rw [mul_left_comm] at hu
  have hw : 1 ≤ (width t:ℝ) := Nat.one_le_cast.mpr (width_pos t)
  have hp : 0 ≤ δ₀ := mul_nonneg zero_le_two (add_nonneg (Lens.depth_pos F hU).le zero_le_one)
  have hm : 0 ≤ (width N:ℝ)⁻¹ := (inv_pos.mpr hn).le
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_right hk
    (mul_nonneg hm (Nat.cast_nonneg _))).trans hu)
  rw [add_mul]
  apply add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hm) hp)
  exact ht.trans_le (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm hw) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end

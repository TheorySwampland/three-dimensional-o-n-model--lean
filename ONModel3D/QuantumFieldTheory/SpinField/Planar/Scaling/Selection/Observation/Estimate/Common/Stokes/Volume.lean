module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Active
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Smooth

/-! The root-cell sum is charged in units of the lattice mesh.
The physical volume is bounded by a fixed power of the cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Response (mesh mesh_val)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Cover (Sizes horizon)
open Ward.Stream (active active_subset)

variable {t u ξ σ : ℝ} {m M N : ℕ}

theorem root_volume (ht : 0 ≤ t) (s : Sizes (spacing t) u 1 m) :
    (mesh (terminal t)).val ^ 3 * ((box (horizon (spacing t) u)).card:ℝ) ≤
      (240 / u^2)^3 := by
  let a := spacing t
  let M := horizon a u
  have ha : 0 < a.val := a.property
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from s.pos)
  have hb : (mesh (terminal t)).val ≤ 2*a.val := by
    rw [mesh_val (Ward.Stream.terminal_pos ht),← one_div]
    exact Ward.terminal_reciprocal ht
  rw [box_card]
  push_cast
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (mesh (terminal t)).property.le (by positivity))
  have h₁ : 2 * (M:ℝ) + 1 ≤ 3 * M := by linarith only [hm]
  have h₂ : a.val * M ≤ 40 / u^2 := s.horizon_bounds.2
  refine (mul_le_mul hb h₁ (by positivity) (by positivity)).trans ?_
  linarith only [h₂,show (240:ℝ) / u^2 = 6 * (40 / u^2) by ring]

theorem volume_saving (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let u := error ξ t^σ
      let M := horizon (spacing t) u
      (mesh (terminal t)).val ^ 3 * ((box M).card:ℝ) *
          (2 * error ξ t^(p+1+6*σ)) ≤ error ξ t^p := by
  have he := Contact.tendsto_power hξ zero_lt_one
  simp only [Real.rpow_one] at he
  filter_upwards [Cover.eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    eventually_ge_atTop (0:ℝ),he.eventually_le_const
      (by positivity : 0 < 1 / (2*240^3:ℝ))] with t hs ht hl
  have hu := Speed.error_pos ξ t
  refine (mul_le_mul_of_nonneg_right (root_volume ht hs) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)] at hl
  calc
    _ = error ξ t^p * (error ξ t * (2 * 240^3)) := by
      rw [Real.rpow_add hu,Real.rpow_add hu,Real.rpow_one,
        show (6:ℝ)*σ = σ*↑(6:ℕ) by push_cast; ring,Real.rpow_mul_natCast hu.le]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hl

theorem active_distance {x : Fin N → Site} {a : Site}
    (hx : ∀ i j, i ≠ j → (Contact.width ξ (2*σ) t:ℝ) ≤ ‖x i - x j‖)
    (hy : a ∈ active M (Contact.width ξ (2*σ) t) x) :
    let L := predictionRadius ξ σ t
    (∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖) ∧
      ∀ i, 24*(L:ℝ) ≤ ‖a - x i‖ := by
  intro L
  let m := Contact.width ξ (2*σ) t
  have hr : 24*(L:ℝ) ≤ m := by exact_mod_cast (show 24*L ≤ m by
    unfold L predictionRadius m
    omega)
  refine ⟨fun i j hij => hr.trans (hx i j hij),fun i => hr.trans ?_⟩
  have hu := (Finset.mem_filter.mp hy).2 i
  rw [mem_box_norm,not_le,Nat.cast_mul,Nat.cast_ofNat] at hu
  exact (show (m:ℝ) ≤ 2*(m:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m]).trans hu.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Gate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A compact exterior window gives sites in the covered region two
dyadic levels deeper. The same coverage holds for inversion probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Filter
open scoped Topology

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_pos)
open Stress.Shear.Net.Quadrature (tile distance)
open Planar.Recovery.Layer.Match.Sphere (unit)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial.Angular
open Correlation (tick tick_add tick_unit)

variable {a : ℕ → Spacing} {D : Set (Point 2)}

private theorem scaled_ratio (s : Spacing) (j : ℕ) :
    (scaledMesh (beat j) s).val * (scaledMesh (beat (j+2)) s).val⁻¹ = 1 / 4 := by
  change (s.val / tick j) * (s.val / tick (j+2))⁻¹ = 1 / 4
  rw [tick_add, show tick 2 = (1 / 4 : ℝ) by norm_num [tick], inv_div]
  field_simp [s.property.ne', (tick_unit j).1.ne']

theorem covered_tile (ha : Vanishing a) (j : ℕ) (hD : IsCompact D)
    (hd : ∀ x ∈ D, (1 / 2 : ℝ) < ‖x‖) :
    ∀ᶠ i in atTop, ∀ᶠ k in atTop, ∀ x ∈ D,
      tile (scaledMesh (beat j) (a i)) x ∈ Removal.covered a (j+2) i k := by
  have hf : Tendsto (fun i => (scaledMesh (beat j) (a i)).val) atTop (𝓝 0) := by
    simpa only [scaledMesh, zero_div] using ha.div_const (beat j).val
  obtain ⟨R, hR⟩ := hD.isBounded.exists_norm_le
  filter_upwards [hf.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with i hi
  let d := scaledMesh (beat j) (a i)
  let d' := scaledMesh (beat (j+2)) (a i)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge ((R + d.val) / d.val)
  filter_upwards [eventually_ge_atTop k₀] with k hk x hx
  have hdist := distance d x
  have hnorm : ‖Stress.position d (tile d x)‖ = d.val * ‖tile d x‖ := norm_sample_site d _
  refine Finset.mem_sdiff.mpr ⟨mem_box_norm.mpr ?_, ?_⟩
  · have hb : d.val * ‖tile d x‖ ≤ R + d.val := by
      rw [← hnorm]
      exact (norm_le_norm_sub_add (Stress.position d (tile d x)) x).trans
        ((add_le_add hdist (hR x hx)).trans_eq (add_comm _ _))
    have hz : ‖tile d x‖ ≤ (R + d.val) / d.val := (le_div_iff₀ d.property).mpr (by
      rw [mul_comm]
      exact hb)
    exact hz.trans (hk₀.trans (Nat.cast_le.mpr hk))
  intro hwall
  have hsite : ‖tile d x‖ ≤ (Removal.widthAt a (j+2) i : ℝ) := mem_box_norm.mp hwall
  have hquarter : d.val * ‖tile d x‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hsite.trans (Nat.floor_le (inv_nonneg.mpr d'.property.le)))
      d.property.le).trans_eq (scaled_ratio (a i) j)
  have hx' : ‖x‖ ≤ d.val * ‖tile d x‖ + d.val := by
    calc
      ‖x‖ ≤ ‖x - Stress.position d (tile d x)‖ + ‖Stress.position d (tile d x)‖ :=
        norm_le_norm_sub_add x _
      _ ≤ d.val + ‖Stress.position d (tile d x)‖ := by
        rw [norm_sub_rev]
        exact add_le_add hdist le_rfl
      _ = _ := by rw [hnorm, add_comm]
  change d.val < 1 / 4 at hi
  linarith only [hx', hquarter, hi, hd x hx]

theorem covered_probe (ha : Vanishing a) (j : ℕ) (Δ : ℝ) (c : ℕ → Spacing) (hD : IsCompact D)
    (hd : ∀ x ∈ D, x ≠ 0 ∧ radius x < 1) :
    ∀ᶠ i in atTop, ∀ᶠ k in atTop, ∀ x ∈ D,
      (Response.probe Δ unit (scaledMesh (beat j) (a i)) (c i)).site x ∈
        Removal.covered a (j+2) i k := by
  have hc : ContinuousOn inversion D := fun x hx =>
    (Stress.Insertion.Radial.inv_continuousAt (hd x hx).1).continuousWithinAt
  have hfar : ∀ y ∈ inversion '' D, (1 / 2 : ℝ) < ‖y‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hr : 1 < radius (inversion x) := by
      rw [Stress.Insertion.Radial.inv_radius (hd x hx).1]
      exact (one_lt_inv₀ (radius_pos (hd x hx).1)).mpr (hd x hx).2
    refine (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    rw [mul_comm]
    exact hr.trans_le (Collision.Ring.radius_le_two_norm (inversion x))
  exact (covered_tile ha j (hD.image_of_continuousOn hc) hfar).mono fun i hi =>
    hi.mono fun k hk x hx => by
      rw [Response.site, show unit.val = 1 from rfl, one_smul]
      exact hk _ ⟨x, hx, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end

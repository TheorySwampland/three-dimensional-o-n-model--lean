module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
import Mathlib.Tactic.FieldSimp

/-! The two extra dyadic steps put the mirror at half the unit
distance. The lower bound on the reflected fourth moment is uniform
in the ratio of radii, the temperature and the chosen row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (repeated)
open Collision.Fusion (step A B near far target target_ne_zero near_concentrates far_concentrates
  weight weight_window mass mass_pos window_estimate Slope)
open Decay.Flat (mesh mesh_val meshRadius_mesh)
open scoped Topology

variable {ρ : Slope} {D c C : ℝ} {β : Band} {j : ℕ}

def rowUnit (β : Band) := varianceUnit _ (input β).positive.twoPoint_nonneg

theorem rowUnit_eq (β : Band) (j : ℕ) :
    (rowUnit β (mesh j)).val ^ 2 * A (XY.freeState β) (2^j) = 1 := by
  have hu : (mesh j).val = ((↑(2^j : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_two, mesh_val]
  have hg := (input β).positive.twoPoint_nonneg
  have he := cell_volume_mul_unit hg (mesh j)
  rw [meshRadius_mesh, hu] at he
  rw [rowUnit, A, NonGaussian.Threshold.boxSum_eq,
    ← amplitude_sq_mul hg (n := 2^j) (by positivity), ← he]
  field_simp

theorem mesh_step (j : ℕ) : mesh (j+2) = step j := Subtype.ext (mesh_val _)

theorem rowUnit_lower (hd : Density D c) (hw : (2:ℝ)^(j+2) * m β ≤ D) :
    c / pointDecayConstant ≤ (rowUnit β (step j)).val^2 * A (XY.freeState β) (2^j) := by
  have hb := in_band β.property
  have hs := free_regular hb
  have h : c * A (XY.freeState β) (2^(j+2)) ≤
      pointDecayConstant * A (XY.freeState β) (2^j) :=
    (hd β β.property (2^(j+2)) (one_le_pow₀ one_le_two)
      (by simpa only [Nat.cast_pow, Nat.cast_two] using hw)).trans
      ((hs.axial_antitone (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j 2))).trans
        (Record.Axis.regular_upper hs (one_le_pow₀ one_le_two)))
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (rowUnit β (mesh (j+2))).val)
  rw [mul_left_comm, rowUnit_eq, mul_one, mul_left_comm, mesh_step] at hh
  exact (div_le_iff₀' pointDecayConstant_pos).mpr hh

theorem window_lower (ht : TwoScale D ρ) (hc : 0 < c) (hd : Density D c) (hC : 1 ≤ C) :
    ∃ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, ∀ (β : Band) (d : ℕ), Pair D ρ C β i (i+d) →
      (2:ℝ)^(i+d+2) * m β ≤ D → ε ≤ repeated (row β (i+d+2)) 2 (near d) (far d) := by
  obtain ⟨b,hb,hh⟩ := ht C hC
  have hp := pointDecayConstant_pos
  have hm := mass_pos
  refine ⟨b * (c / pointDecayConstant)^2 / mass^4, by positivity, ?_⟩
  filter_upwards [hh] with i hi β d h hw
  let S : LatticeFamily := latticeField (fun _ => ⟨1, zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField _
  have he : law (XY.freeState β) S (rowUnit β) (step (i+d)) = row β (i+d+2) := by
    change _ = (XY.freeState β).map (latticeField (rowUnit β) (mesh (i+d+2)))
    rw [← (lattice_scaled hS (rowUnit β)).eq_latticeField, mesh_step]
    rfl
  rw [← he]
  exact window_estimate hS hb (div_pos hc hp) (rowUnit_lower hd hw)
    (hi β (i+d) h _ (weight_window (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

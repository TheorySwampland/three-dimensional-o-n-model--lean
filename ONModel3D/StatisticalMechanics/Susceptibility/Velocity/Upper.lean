module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Cone
public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Support

/-! A periodic cone has support bounded by the cardinality of Q_{12r},
uniformly in the period. Its positive-field energy is therefore controlled
by a constant times r³ times the radial moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (mem_box_iff card_box)
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open Stiffness.Slab (fieldKernel)
open Window (radius)
open Moment (X radial)
open scoped Topology

variable {r : ℕ} {L : Side} {C h : ℝ}

def support (r : ℕ) (i : Fin 3) (L : Side) : Finset (Cube L) :=
  Finset.univ.filter fun z => radius (z - project L (anchor r i)) ≤ 12*r

theorem cone_off (r : ℕ) (i : Fin 3) (z : Cube L) (hz : z ∉ support r i L) :
    cone r i L z = 0 := by
  have he : 12*r < radius (z - project L (anchor r i)) := by
    simpa [support] using hz
  exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast he.le))

theorem support_card (hr : 1 ≤ r) (i : Fin 3) (L : Side) :
    ((support r i L).card : ℝ) ≤ (25 * (r : ℝ))^3 := by
  let a := project L (anchor r i)
  have hm : (support r i L).card ≤ (box (12*r)).card := by
    apply Finset.card_le_card_of_injOn (fun z => Kernel.lift (z-a))
    · intro z hz
      exact mem_box_iff.mpr (Finset.mem_filter.mp hz).2
    · exact ((Kernel.lift_injective L).comp (Equiv.subRight a).injective).injOn
  apply (Nat.cast_le.mpr hm).trans
  rw [card_box]
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 3

theorem cone_upper (hr : 1 ≤ r) (i : Fin 3) (h : ℝ) (L : Side) :
    pair Finset.univ (periodic h L) (gap (cone r i L)) ≤
      2 * (25 * (r : ℝ))^3 * ∑ z, (radius z : ℝ)^2 * periodic h L z := by
  apply (support_le (support r i L) (W := fun z => (radius z : ℝ)^2)
    (periodic_nonneg h L) (cone_off r i) (cone_gap r i)).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (support_card hr i L) (by norm_num))
    (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (periodic_nonneg h L z))

/-- The field-axis transverse second moment, before multiplying by h². -/
def moment (h : ℝ) := radial (fieldKernel (N := 2) betaChi 0 1 h)

theorem moment_nonneg (hh : 0 < h) : 0 ≤ moment h :=
  Moment.radial_nonneg (by decide) (by decide) betaChi_pos hh

theorem affine_le (hC : 0 < C) (hRay : Ray.Estimate C) (hh : 0 < h) (hr : 1 ≤ r)
    (i : Fin 3) :
    pair (box (3*r)) G (gap (affine r i)) ≤
      C * (1 + factor * (h^2 * (r : ℝ)^3 * X r)) * (2 * (25 * (r : ℝ))^3 * moment h) := by
  have ht : Tendsto (fun L : Side => ∑ z, (radius z : ℝ)^2 * periodic h L z)
      atTop (𝓝 (moment h)) :=
    Kernel.tendsto_radius (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
  have hm := moment_nonneg hh
  exact compare hC hRay hh hr (Finset.Subset.refl _) (F := cone r i)
    (fun _ => tendsto_cone i) (ht.const_mul _) (cone_upper hr i h) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end

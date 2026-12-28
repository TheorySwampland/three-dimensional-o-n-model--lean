module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Door
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Trial

/-!
# Fixed proportions of the lattice length
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)


/-- The inner radius is fixed before either family of narrow tubes. -/
def scale (n : ℕ) := n / 256

structure Frame (n w : ℕ) : Prop where
  wide : 8 ≤ w
  short : 256 * w ≤ n

variable {n w l v L M : ℕ} {x : Site}

theorem frame_eventually (hL : 256 ≤ L) :
    ∀ᶠ n : ℕ in atTop, Frame n (n / L) := by
  filter_upwards [eventually_ge_atTop (8 * L)] with n hn
  have hl : 0 < L := by omega
  exact ⟨(Nat.le_div_iff_mul_le hl).mpr hn,
    (Nat.mul_le_mul_right _ hL).trans (Nat.mul_div_le n L)⟩

theorem thin_eventually (hL : 256 ≤ L) (hM : 16 * L ≤ M) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n / M ∧ 16 * (n / M) ≤ n / L := by
  filter_upwards [eventually_ge_atTop M] with n hn
  have hm : 0 < M := by omega
  refine ⟨(Nat.le_div_iff_mul_le hm).mpr (by simpa using hn),
    (Nat.le_div_iff_mul_le (show 0 < L by omega)).mpr ?_⟩
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hM).trans (Nat.mul_div_le n M)

theorem ratio_length (hL : 0 < L) (hw : 1 ≤ n / L) :
    (L : ℝ)⁻¹ * n ≤ 2 * ((n / L : ℕ) : ℝ) := by
  have hlt := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (n / L))
  rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hL)]
  exact_mod_cast hlt.le.trans (Nat.mul_le_mul_right L (by omega : (n / L).succ ≤ 2 * (n / L)))

theorem full_length (hL : 0 < L) (hw : 8 ≤ n / L) :
    n ≤ (2 * L) * (n / L - 2) := by
  have hlt := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (n / L))
  rw [mul_right_comm]
  exact hlt.le.trans (Nat.mul_le_mul_right L (by omega))

namespace Frame

variable (h : Frame n w)

include h

theorem half : n/2 + 8*w + 1 ≤ n := by
  obtain ⟨_, _⟩ := h
  omega

theorem inner : w ≤ scale n := by
  unfold scale
  have := h.short
  omega

theorem base : 3 ≤ scale n := by have := h.inner; have := h.wide; omega

theorem center : 16 * scale n ≤ n / 2 := by
  have := h.inner
  unfold scale at *
  omega

theorem core_subset : box (16 * scale n) ⊆ volume (n/2) w :=
  box_volume h.center

theorem ambient : volume (n/2) w ⊆ box n :=
  volume_box.trans (Cut.box_subset (by have := h.half; omega))

theorem output_subset : unionOf (output (n / 2) w) ⊆ volume (n / 2) w := by
  intro x hx
  obtain ⟨_, hi⟩ := mem_unionOf.mp hx
  have := h.wide
  exact slab_volume (by omega) (by omega) hi

end Frame

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end

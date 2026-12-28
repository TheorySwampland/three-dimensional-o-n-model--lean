module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Coordinate

/-! Local test windows in the annulus between the two wired blocks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical
open Weak (center_norm zone)

variable {s t u : ℕ} {z x : Site}

theorem zone_high (hz : z ∈ zone s t) : ‖z‖ ≤ 3 * (s:ℝ) := by
  have hu := mem_box_norm.mp (Finset.mem_filter.mp hz).1
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hu

theorem zone_small (hs : 1 ≤ s) (hu : 4*u ≤ s) (hz : z ∈ zone s t) (hx : x ∈ box s) :
    x-z ∉ box u := by
  intro hm
  have hh := norm_le_norm_sub_add z x
  rw [norm_sub_rev] at hh
  have h₀ := (Finset.mem_filter.mp hz).2.1
  have h₁ : 4*(u:ℝ) ≤ s := by exact_mod_cast hu
  linarith only [h₀,h₁,hh,mem_box_norm.mp hx,mem_box_norm.mp hm,
    show 0 < (s:ℝ) from Nat.cast_pos.mpr hs]

theorem zone_add (hu : u ≤ s) (hz : z ∈ zone s t) (hx : x ∈ box u) :
    z+x ∈ box (4*s) := by
  rw [mem_box_norm]
  push_cast
  refine (norm_add_le _ _).trans ?_
  linarith only [zone_high hz,mem_box_norm.mp hx,(Nat.cast_le (α := ℝ)).mpr hu]

theorem zone_external (hs : 1 ≤ s) (hu : u ≤ s) (hz : z ∈ zone s t)
    (hx : x ∈ box (10*s)) : x-(Wire.center s+z) ∉ box u := by
  intro hm
  have hh := norm_le_norm_sub_add (Wire.center s) x
  have hh' := norm_le_norm_sub_add (x-Wire.center s) z
  rw [center_norm,norm_sub_rev] at hh
  rw [sub_sub] at hh'
  have h₀ := mem_box_norm.mp hx
  push_cast at h₀
  linarith only [hh,hh',h₀,zone_high hz,mem_box_norm.mp hm,(Nat.cast_le (α := ℝ)).mpr hu,
    show 0 < (s:ℝ) from Nat.cast_pos.mpr hs]

theorem zone_remote (hs : 1 ≤ s) (hu : u ≤ s) (hz : z ∈ zone s t)
    (hx : x-Wire.center s ∈ box s) : x-z ∉ box (u+1) := by
  intro hm
  have hh := norm_le_norm_sub_add (Wire.center s) x
  rw [center_norm,norm_sub_rev] at hh
  have h₀ := mem_box_norm.mp hm
  push_cast at h₀
  linarith only [hh,h₀,zone_high hz,mem_box_norm.mp hx,norm_le_norm_sub_add x z,
    (Nat.cast_le (α := ℝ)).mpr hu,show (1:ℝ) ≤ s from Nat.one_le_cast.mpr hs]

theorem shifted_room (hu : u ≤ s) (hz : z ∈ zone s t) (hx : x ∈ box u) :
    Wire.center s+z+x ∈ box (44*s) := by
  have h₀ := mem_box_norm.mp (zone_add hu hz hx)
  rw [add_assoc,mem_box_norm]
  push_cast at h₀ ⊢
  linarith only [h₀,norm_add_le (Wire.center s) (z+x),center_norm s]

theorem right_nontrivial {N : ℕ} (hs : 1 ≤ s) (hN : 44*s ≤ N) :
    (Weak.right s N).Nontrivial := by
  let e : Site := Pi.single 0 1
  have he : ‖e‖ = 1 := by rw [show e = Pi.single 0 1 from rfl,Pi.norm_single,norm_one]
  have he' : e ∈ box s := mem_box_norm.mpr (he.trans_le (Nat.one_le_cast.mpr hs))
  have h₀ : Wire.center s ∈ box N := mem_box_norm.mpr (by
    rw [center_norm]
    exact_mod_cast (show 40*s ≤ N by omega))
  have h₁ : Wire.center s+e ∈ box N := by
    apply mem_box_norm.mpr
    refine (norm_add_le _ _).trans ?_
    rw [center_norm,he]
    exact_mod_cast (show 40*s+1 ≤ N by omega)
  refine ⟨⟨_,h₀⟩,Weak.mem_right.mpr ?_,⟨_,h₁⟩,Weak.mem_right.mpr ?_,?_⟩
  · simp [mem_box_norm]
  · simpa only [add_sub_cancel_left] using he'
  · intro h
    have hx : Wire.center s = Wire.center s + e := congrArg Subtype.val h
    have hy := add_left_cancel (show Wire.center s + 0 = Wire.center s + e by rw [add_zero]; exact hx)
    rw [← hy,norm_zero] at he
    exact zero_ne_one he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

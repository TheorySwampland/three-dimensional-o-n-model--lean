module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Space

/-! Rounding the reference radius moves only the endpoint of its second spin. Both displacements are covered by the ordinary letter error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

theorem axis_distance (m n : ℕ) : ‖axis m - axis n‖ = |(m:ℝ)-n| := by
  rw [axis,axis,← Pi.single_sub,Pi.norm_single,Int.norm_eq_abs,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast]

theorem distance {d : ℕ} (hd : 16*N ≤ d*width L)
    (hu : d*width L ≤ D*N) (hn : 2*width L ≤ N)
    (hq : |q.val⁻¹ / width L - (d:ℝ)| ≤ 1) :
    N ≤ meshRadius q ∧
      (meshRadius q:ℝ) ≤ ((D:ℝ)+1)*N ∧
      axis (meshRadius q) - axis (d*width L) ∈ box (10*width L) := by
  have hl : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos L)
  have hq' := mul_le_mul_of_nonneg_right hq (abs_nonneg (width L:ℝ))
  rw [← abs_mul] at hq'
  simp only [abs_of_pos hl,sub_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hq'
  have he : (16:ℝ)*N ≤ (d:ℝ)*width L := by exact_mod_cast hd
  have hf : (d:ℝ)*width L ≤ (D:ℝ)*N := by exact_mod_cast hu
  have hg : (2:ℝ)*width L ≤ N := by exact_mod_cast hn
  have hh : (1:ℝ) ≤ width L := by exact_mod_cast width_pos L
  have h₁ : 1 ≤ q.val⁻¹ := by linarith only [(abs_le.mp hq').1,he,hg,hh]
  have hm : meshRadius q = ⌊q.val⁻¹⌋₊ := max_eq_right ((Nat.one_le_floor_iff _).mpr h₁)
  rw [hm]
  have hx := Nat.floor_le (zero_le_one.trans h₁)
  have hy := Nat.lt_floor_add_one q.val⁻¹
  refine ⟨(Nat.cast_le (α := ℝ)).mp ?_,?_,?_⟩
  · linarith only [hy,(abs_le.mp hq').1,he,hg,hh]
  · linarith only [hx,(abs_le.mp hq').2,hf,hg,hh]
  rw [mem_box_norm,axis_distance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith only [hy,(abs_le.mp hq').1,hh],
    by linarith only [hx,(abs_le.mp hq').2,hh]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end

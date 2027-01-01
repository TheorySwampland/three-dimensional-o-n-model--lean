module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Leaf.Rim
import Mathlib.Tactic.Linarith

/-! The great-circle bridge and its inner version use the same three physical disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Metric Real
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (size offset post unit)
open scoped Pointwise

variable {θ r d s t u w h p : ℝ} {F E : Set ℂ}

open Congruence (Aim)

theorem pole (ht : θ ∈ belt) (hr : r ∈ widths) :
    ∃ b ∈ Icc (1/100:ℝ) 1, Bow.cap (θ,r) 0 0 = ball 0 b := by
  have hp : (Aim.mark 0 0).Safe :=
    Aim.mark_safe ht (mem_insert_of_mem _ ⟨le_rfl,by norm_num⟩)
  have hd : 1/4 ≤ (Aim.mark 0 0).factor θ r := by
    rw [Aim.factor,le_div_iff₀ (mul_pos (Latitude.sin_pos_belt ht) (Aim.denom hp hr))]
    have hi := mul_le_of_le_one_left (Aim.denom hp hr).le (sin_le_one θ)
    change sin θ * (cos r+cos 0) ≤ cos r+cos 0 at hi
    change 1/4 * (sin θ*(cos r+cos 0)) ≤ _
    rw [cos_zero] at hi ⊢
    linarith only [hi,Aim.cos_width hr,Latitude.cos_lower ht]
  refine ⟨(Aim.mark 0 0).factor θ r*sin r,⟨?_,?_⟩,?_⟩
  · exact (show (1:ℝ)/100 ≤ 1/4*(2/5) by norm_num).trans (mul_le_mul hd
      (Tip.radius_bounds hr).1 (by norm_num) (Aim.factor_pos hp ht hr).le)
  · exact (mul_le_mul (Aim.factor_le hp ht hr) (Aim.sin_width hr)
      (Latitude.widths_sin hr).le (by norm_num)).trans (by norm_num)
  have he : (Aim.mark 0 0).w = 0 := by
    apply Complex.ext <;> simp [Aim.mark]
  rw [← Aim.mark_cut,Aim.cut_eq hp ht hr,he,smul_zero]

theorem far (g : Bow.Fan.Data θ d r) (w : ℝ) (hw : w ∈ tiny) (hd : w/10 ≤ d) :
    w^3 ≤ dist (post θ d π r) (post θ d 0 r) := by
  rw [← sq_le_sq₀ (pow_nonneg hw.1.le _) dist_nonneg,post,post,Bow.Fan.on_ray,
    sub_zero,cos_pi]
  have hh := (small_offset g hw hd π).1.trans_eq (g.norm π)
  linarith only [pow_le_pow_left₀ (pow_nonneg hw.1.le _) hh 2,sq_nonneg (offset θ d r)]

theorem three (g : Bow.Fan.Data θ d r) (hw : w ∈ tiny) (hd : w/10 ≤ d) :
    let U := Bow.join (θ,r) d π 0
    let B := Bow.cap (θ,r) 0 0
    IsOpen U ∧ IsOpen B ∧ U ∪ B ⊆ Physical.hull (radius (θ,r)) ∧
      Support w U (U ∪ B) ∧ Support w (B ∩ U) B := by
  obtain ⟨b,hb,he⟩ := pole g.base g.radius
  have hκ := ratio_mem (z := (θ,r)) ⟨g.base,g.radius⟩
  have hp : 0 < Physical.thickness (radius (θ,r)) :=
    one_div_pos.mpr (add_pos (zero_lt_one.trans hκ.1) zero_lt_one)
  let U := Bow.join (θ,r) d π 0
  have hu : IsOpen U := by
    unfold U Bow.join
    rw [g.disk,g.disk]
    exact isOpen_ball.union isOpen_ball
  have hi := union_subset (contained g π) (contained g 0)
  have hf : frontier U ⊆ sphere (post θ d π r) (Bow.Fan.size θ d r) ∪ sphere (post θ d 0 r) (Bow.Fan.size θ d r) :=
    (frontier_union_subset ..).trans (union_subset_union (inter_subset_left.trans (circle g π))
      (inter_subset_right.trans (circle g 0)))
  have hb' : b ∈ Icc (1/100:ℝ) 3 := ⟨hb.1,hb.2.trans (by norm_num)⟩
  have hc := support (F := U) (E := ball 0 b) hw (small_offset g hw hd π) (small_offset g hw hd 0)
    (far g w hw hd) ⟨(by norm_num : (1:ℝ)/100 ≤ 9/100).trans g.range.1,g.range.2.trans (by norm_num)⟩
    hb' hb' (.inl rfl) (union_subset_union hf (frontier_ball_subset_sphere.trans subset_union_left))
  dsimp only
  rw [he]
  refine ⟨hu,isOpen_ball,union_subset hi (ball_subset_ball (by linarith only [hb.2,hp])),?_,?_⟩
  · intro I ho hh
    exact hc I ho (hh.trans (union_subset subset_union_left
      ((frontier_union_subset ..).trans (union_subset_union inter_subset_left inter_subset_right))))
  intro I ho hh
  exact hc I ho (hh.trans (union_subset ((frontier_inter_subset ..).trans
    (union_subset (inter_subset_left.trans subset_union_right)
      (inter_subset_right.trans subset_union_left))) subset_union_right))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Rim

/-! After exchanging the two positive exits, the two chosen negative
labels may belong to different original windows. Enlarge the annulus
about the first root once to include every such ordered pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {y z w : Cell N} {U W : Cell N × Cell N}

structure Wide (V : Contact.Annulus) (j : ℕ) (x y z : Cell N) : Prop where
  inside : z.val ∈ box (2^j)
  left : 9*(2:ℝ)^(j-V.L) ≤ dist z.val x.val
  right : 9*(2:ℝ)^(j-V.L) ≤ dist z.val y.val
  annulus : ‖z.val - x.val‖ ∈ Set.Icc (V.a/4 * 2^j) ((V.A+V.a/2+1) * 2^j)

theorem wide (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j)
    (hu : U ∈ Saving.ends V N j x.val) (hw : W ∈ Saving.ends V N j y.val)
    (hy : dist y.val x.val ≤ (2:ℝ)^(j-V.L)) (hz : z ∈ ends U W) :
    Wide V j x y z := by
  obtain ⟨h₁,h₂⟩ := ends_far hm hj hu hw hy hz
  have h := Contact.space hm (show j-V.L + V.L ≤ j by omega)
  rw [Nat.cast_pow,Nat.cast_two] at h
  have ht : (2:ℝ)^(j-V.L) ≤ 2^j := pow_le_pow_right₀ one_le_two (Nat.sub_le ..)
  have hp := show 0 < (2:ℝ)^(j-V.L) by positivity
  rcases ends_rim hu hw hz with hu'|hv'
  · obtain ⟨_,hi,ha,hb⟩ := Finset.mem_filter.mp hu'
    exact ⟨hi,h₁,h₂,by linarith only [ha,h,hp],by linarith only [hb,hp,ht]⟩
  obtain ⟨_,hi,ha,hb⟩ := Finset.mem_filter.mp hv'
  rw [← dist_eq_norm] at ha hb
  refine ⟨hi,h₁,h₂,?_⟩
  rw [← dist_eq_norm]
  exact ⟨by linarith only [ha,h,hy,hp,dist_triangle z.val x.val y.val,dist_comm x.val y.val],
    by linarith only [hb,hy,ht,dist_triangle z.val y.val x.val]⟩

theorem Wide.split (hz : Wide V j x y z) (hw : Wide V j x y w)
    (h : SplitBound j k (V.a/4) (V.A+V.a/2+1) ε)
    (ha : dist a.val x.val ≤ 3*(2:ℝ)^(j-k)) (hb : dist b.val x.val ≤ 3*(2:ℝ)^(j-k)) :
    kernel (G N) 1 (plain (a,b) z w) ≤ ε * axial ν (2^j)^2 := by
  refine (plain_le a b z w).trans (h x.val (z.val,w.val) ?_ a.val b.val ha hb)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz.inside,hw.inside⟩,hz.annulus,hw.annulus⟩

theorem Wide.far (hz : Wide V j x y z) (hk : V.L ≤ k) :
    2*(2:ℝ)^(j-k) ≤ dist z.val x.val := by
  have h : (2:ℝ)^(j-k) ≤ 2^(j-V.L) := pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hk j)
  linarith only [h,hz.left,show 0 < (2:ℝ)^(j-k) by positivity]

theorem Wide.out (hz : Wide V j x y z) (hk : V.L ≤ k) (hq : k ≤ q) :
    ¬ ball x.val ((2:ℝ)^(j-q)) z :=
  not_lt.mpr ((pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hq j)).trans
    ((le_mul_of_one_le_left (by positivity) one_le_two).trans (hz.far hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end

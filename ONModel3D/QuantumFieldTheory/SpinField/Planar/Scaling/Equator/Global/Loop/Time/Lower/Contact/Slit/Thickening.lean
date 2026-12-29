module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Reduce
import Mathlib.Tactic.Linarith

/-! Footprints of the unread neighborhoods along a curved slit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening (disk)
open Arm.Opening.Guard (fat mem_fat)

variable {ω : Circle × ℂ} {U P : Finset Sweep.Site} {r e v : ℝ} {i : Sweep.Site}

theorem fat_column (f : Curve) (hr : 0 < r) (hv : v ≤ 1)
    (hp : P ⊆ sites ω (seam f r e)) (hi : i ∈ fat ω U P (v*r)) :
    position ω i ∈ Column f (e+2*v) r := by
  obtain ⟨_,j,hj,hd⟩ := mem_fat.mp hi
  have hseam := (mem_sites (window_seam f r e).bounded).mp (hp hj)
  have hnear : |(position ω j).re - f.line r (position ω j).im| < e*r :=
    lt_of_not_ge fun h => hseam.2 ⟨hseam.1,h⟩
  have hbase := abs_le.mp hnear.le
  have him := (Complex.abs_im_le_norm _).trans (disk.mp hseam.1).le
  have hx := (Complex.abs_re_le_norm _).trans hd
  have hy := (Complex.abs_im_le_norm _).trans hd
  rw [Complex.sub_re,abs_le] at hx
  rw [Complex.sub_im] at hy
  have hline := abs_le.mp ((f.line_lip hr (position ω i).im (position ω j).im).trans
    (show |(position ω i).im-(position ω j).im|/4 ≤ v*r/4 by linarith only [hy]))
  rw [abs_le] at hy him
  have hv' := mul_le_mul_of_nonneg_right hv hr.le
  have hv₀ := (norm_nonneg _).trans hd
  constructor
  · exact abs_le.mpr ⟨by linarith only [hx.1,hbase.1,hline.2,hv₀],
      by linarith only [hx.2,hbase.2,hline.1,hv₀]⟩
  exact abs_le.mpr ⟨by linarith only [him.1,hy.1,hv'],by linarith only [him.2,hy.2,hv']⟩

theorem fat_norm (f : Curve) (hp : P ⊆ sites ω (seam f r e))
    (hi : i ∈ fat ω U P (v*r)) : ‖position ω i‖ ≤ (1+v)*r := by
  obtain ⟨_,j,hj,hd⟩ := mem_fat.mp hi
  have hseam := (mem_sites (window_seam f r e).bounded).mp (hp hj)
  have h := norm_sub_norm_le (position ω i) (position ω j)
  linarith only [h,hd,(disk.mp hseam.1).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end

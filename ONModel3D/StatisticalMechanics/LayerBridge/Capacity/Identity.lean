module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Write both angle derivatives as covariances. Combining the uniform
rotation and the rotation localized on the first source leaves the
edge response minus the current variance, os/vector/shell.md, lines
29–44 and ising-ii/center.md, lines 29–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

variable [Fintype I] {F G D X Y Z B R : (I → Spin N) → ℝ}

theorem change_mean (hH : Continuous H) (hD : Continuous D) (hF : Continuous F)
    (hG : Continuous G) (hd : Changes a j r H D) (hf : Changes a j r F G) :
    mean H G = -covariance H F D := by
  rw [covariance,mean_derivative_zero hH hD hd,mul_zero,sub_zero]
  exact variation hH hD hF hG hd hf

theorem covariance_add (hH : Continuous H) (hF : Continuous F)
    (hG : Continuous G) (hD : Continuous D) :
    covariance H F (fun σ => G σ + D σ) = covariance H F G + covariance H F D := by
  have hi : Continuous (fun σ => F σ * G σ) := hF.mul hG
  have hj : Continuous (fun σ => F σ * D σ) := hF.mul hD
  simp only [covariance,mul_add]
  rw [mean_add H hi hj hH,mean_add H hG hD hH]
  ring

theorem covariance_sub (hH : Continuous H) (hF : Continuous F)
    (hG : Continuous G) (hD : Continuous D) :
    covariance H F (fun σ => G σ - D σ) = covariance H F G - covariance H F D := by
  have hi : Continuous (fun σ => F σ * G σ) := hF.mul hG
  have hj : Continuous (fun σ => F σ * D σ) := hF.mul hD
  simp only [covariance,mul_sub]
  rw [mean_sub H hi hj hH,mean_sub H hG hD hH]
  ring

theorem covariance_scale (H F G : (I → Spin N) → ℝ) (t : ℝ) :
    covariance H F (fun σ => t * G σ) = t * covariance H F G := by
  simp only [covariance,mul_left_comm _ t,mean_const_mul]
  ring

theorem variance_nonneg (hH : Continuous H) (hF : Continuous F) :
    0 ≤ covariance H F F := by
  simp only [covariance,← sq,sub_nonneg]
  exact sq_mean_le hH hF

theorem capacity_identity (hH : Continuous H) (hX : Continuous X) (hY : Continuous Y)
    (hZ : Continuous Z) (hB : Continuous B) (hR : Continuous R)
    (hd : Changes a j (fun _ => 1) H (fun σ => t * Y σ + s * Z σ))
    (hy : Changes a j (fun _ => 1) Y (fun σ => -X σ))
    (hd' : Changes a j r H (fun σ => t * Y σ - B σ))
    (hy' : Changes a j r Y (fun σ => -X σ))
    (hb : Changes a j r B R) :
    t * s * covariance H Y Z = mean H R - covariance H B B := by
  have ht : Continuous (fun σ => t * Y σ) := hY.const_mul _
  have hs : Continuous (fun σ => s * Z σ) := hZ.const_mul _
  have hg := change_mean (D := fun σ => t * Y σ + s * Z σ) hH (ht.add hs) hY hX.neg hd hy
  have hl := change_mean (D := fun σ => t * Y σ - B σ) hH (ht.sub hB) hY hX.neg hd' hy'
  have hr := change_mean (D := fun σ => t * Y σ - B σ) hH (ht.sub hB) hB hR hd' hb
  rw [covariance_add hH hY ht hs,covariance_scale,covariance_scale] at hg
  rw [covariance_sub hH hY ht hB,covariance_scale] at hl
  rw [covariance_sub hH hB ht hB,covariance_scale,covariance_comm H B Y] at hr
  have he : s * covariance H Y Z = -covariance H Y B := by linarith only [hg,hl]
  rw [mul_assoc,he,hr]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end

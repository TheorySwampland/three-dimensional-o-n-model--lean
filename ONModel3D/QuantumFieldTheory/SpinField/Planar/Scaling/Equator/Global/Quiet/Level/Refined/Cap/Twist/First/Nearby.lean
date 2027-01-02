module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each active strip label is close to the corresponding digit
of the terminal disk center. The number of possible labels depends
only on the radius-to-mesh ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First

open Set Metric
open Refined.Boundary (Located Position digits nearby)
open Refined.Valuation (Grid Strips)

variable {ι : Type*} {q : Grid ι} {a : Strips ι} {i : ι} {X : Finset ι}
    {k d : ℕ} {z : ι → ℂ} {s w : ℝ} {p c : ℂ}

theorem located (h : Located a z X s c) (hs : 0 < s) (hi : i ∈ X)
    (hv : |dist p c - (k:ℝ)*s| ≤ 2*s) (hd : dist (z i) p ≤ w)
    (hw : w + 4*s ≤ (d:ℝ)*s) :
    a.label i ≤ k+d ∧ k ≤ a.label i+d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h i hi)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  have he : (a.label i:ℝ) ≤ (k:ℝ)+d :=
    (mul_le_mul_iff_left₀ hs).mp (by linarith only [h₁,h₄,hd,hw,dist_triangle (z i) p c])
  have hf : (k:ℝ) ≤ (a.label i:ℝ)+d :=
    (mul_le_mul_iff_left₀ hs).mp (by
      linarith only [h₂,h₃,hd,hw,dist_triangle p (z i) c,dist_comm p (z i)])
  exact ⟨by exact_mod_cast he,by exact_mod_cast hf⟩

theorem near (h : Position q z X s) (hi : i ∈ X) (hd : dist (z i) p ≤ w)
    (hw : w + 4*s ≤ (d:ℝ)*s) : nearby q (digits s p) d i := by
  have he (c : ℂ) : |dist p c - (⌊dist p c/s⌋₊:ℝ)*s| ≤ 2*s := by
    have h₁ := (le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg (dist_nonneg : 0 ≤ dist p c) h.pos.le))
    have h₂ := (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one (dist p c/s))
    exact abs_le.mpr ⟨by linarith only [h₁,h.pos],by linarith only [h₂,h.pos]⟩
  exact ⟨located h.x h.pos hi (he _) hd hw,located h.y h.pos hi (he _) hd hw,
    located h.zed h.pos hi (he _) hd hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.First
end

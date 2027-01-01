module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Three candidate radii suffice to avoid both intersections of
the fixed angular cut with the unit circle. The moving cut is
centered on the current direction and is already clear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

structure Selected (e : ℂ) (w r : ℝ) : Prop where
  lower : 20*w ≤ r
  upper : r ≤ 60*w
  first : 8*w ≤ |r - dist e 1|
  second : 8*w ≤ |r - dist e (-1)|

theorem select (e : ℂ) (hw : 0 < w) : ∃ r : ℝ, Selected e w r := by
  by_contra h
  have hv (r : ℝ) (hl : 20*w ≤ r) (hu : r ≤ 60*w) :
      |r - dist e 1| < 8*w ∨ |r - dist e (-1)| < 8*w := by
    by_cases hh : 8*w ≤ |r - dist e 1|
    · exact .inr (lt_of_not_ge fun hs => h ⟨r,hl,hu,hh,hs⟩)
    exact .inl (lt_of_not_ge hh)
  have h₁ := hv (20*w) le_rfl (by linarith only [hw])
  have h₂ := hv (40*w) (by linarith only [hw]) (by linarith only [hw])
  have h₃ := hv (60*w) (by linarith only [hw]) le_rfl
  simp only [abs_lt] at h₁ h₂ h₃
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hw]

theorem Selected.faces (h : Selected e w r) (hw : 0 < w) (hl : w ≤ 1/10000)
    (he : ‖e‖ = 1) (hz : dist z e = r) :
    8*w ≤ dist z 1 ∧ 8*w ≤ dist z (-1) ∧ 8*w ≤ dist z (-e) ∧ 8*w ≤ dist z e := by
  have hv (a : ℂ) (ha : 8*w ≤ |r - dist e a|) : 8*w ≤ dist z a := by
    have ht := abs_dist_sub_le z a e
    rw [hz,dist_comm a e] at ht
    exact ha.trans ht
  have hn : dist (-e) e = 2 := by
    rw [dist_eq_norm,show -e - e = -(2*e) by ring,norm_neg,norm_mul,he,mul_one]
    norm_num
  exact ⟨hv _ h.first,hv _ h.second,
    by linarith only [dist_triangle_left (-e) e z,hz,hn,h.upper,hl,dist_comm (-e) z,dist_comm e z],
    by linarith only [hz,h.lower,hw]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Two sequences of bounded observations at unit scale determine all
the physical annuli. Their supports are transported by the same
pullback used to change the field calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

theorem resize_annular {b : ℝ} {F : Test} (Δ : ℝ) (r : Spacing) (h : Annular b F) :
    Annular (r.val * b) (resize Δ r F) := by
  intro ω η he
  apply h (field Δ r ω) (field Δ r η)
  intro g hg
  change r.val ^ (Δ-3) * ω (Dilation.pull (reciprocalScale r) g) =
    r.val ^ (Δ-3) * η (Dilation.pull (reciprocalScale r) g)
  apply congrArg (r.val ^ (Δ-3) * ·)
  apply he
  intro x hx
  change g (r.val⁻¹ • x) = 0
  apply hg
  intro hy
  have hs : radius (r.val⁻¹ • x) = r.val⁻¹ * radius x :=
    Stress.Geometry.radius_smul (inv_pos.mpr r.property).le x
  rw [Set.mem_Ioo,hs,← div_eq_inv_mul,lt_div_iff₀ r.property,div_lt_iff₀ r.property] at hy
  exact hx ⟨by linarith only [hy.1],by linarith only [hy.2]⟩

structure Template where
  outer : ℕ → Test
  inner : ℕ → Test
  support : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop,
    Annular 1 (outer m) ∧ ∃ b : ℝ, 0 < b ∧ b < δ ∧ Annular b (inner m)

namespace Template

variable (T : Template) (Δ : ℝ)

def scale (F : Test) (a : ℝ) : Test :=
  if ha : 0 < a then resize Δ ⟨a,ha⟩ F else 0

theorem scale_one (F : Test) : scale Δ F 1 = F := by
  rw [scale,dite_eq_left one_pos,resize_one]

def annulus : Annulus where
  outer a m := scale Δ (T.outer m) a
  inner a m := scale Δ (T.inner m) a
  support := by
    intro a ha δ hδ
    filter_upwards [T.support (min (1/4) δ) (lt_min (by norm_num) hδ)] with m hm
    obtain ⟨ho,b,hb,hb',hi⟩ := hm
    have ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
    simp only [scale,dite_eq_left ha]
    refine ⟨?_,a*b,mul_pos ha hb,?_,?_,resize_annular Δ ⟨a,ha⟩ hi⟩
    · simpa only [mul_one] using resize_annular Δ ⟨a,ha⟩ ho
    · linarith only [mul_lt_mul_of_pos_left h₁ ha]
    · simpa only [mul_comm δ] using mul_lt_mul_of_pos_left h₂ ha

theorem scaled_outer (a : Spacing) (m : ℕ) :
    (T.annulus Δ).outer a.val m = resize Δ a (T.outer m) := by
  simp only [annulus,scale,dite_eq_left (show 0 < a.val from a.property)]

theorem scaled_inner (a : Spacing) (m : ℕ) :
    (T.annulus Δ).inner a.val m = resize Δ a (T.inner m) := by
  simp only [annulus,scale,dite_eq_left (show 0 < a.val from a.property)]

@[simp] theorem unit_outer (m : ℕ) : (T.annulus Δ).outer 1 m = T.outer m := scale_one Δ _
@[simp] theorem unit_inner (m : ℕ) : (T.annulus Δ).inner 1 m = T.inner m := scale_one Δ _

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end

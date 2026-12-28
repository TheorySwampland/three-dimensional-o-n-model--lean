module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Reading
import Mathlib.Tactic.Linarith

/-! # The measured front is exactly flat on both margins

After recentering, the only changes in ordinate are at R, 3R
and the single interior jump. All possible tied lattice readings
are excluded by four line conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

open Shoulder.Corner (UntiedFront front)
open Inner.Polygon (rootCost)

def profile (R : ℝ) (g : ℝ → ℝ) (t y : ℝ) := -translate R g t (2*R-y)

theorem measurable_profile (R : ℝ) (hg : Measurable g) (t : ℝ) :
    Measurable (profile R g t) := by
  let k : ℝ → ℝ × ℝ := fun y => (t,2*R-y)
  have hk : Measurable k := measurable_const.prodMk (measurable_const.sub measurable_id')
  exact ((translate_measurable R hg).comp hk).neg

theorem profile_bound (hg : Simple R e g) (he : e ≤ R/8) (ht : |t| ≤ e) (y : ℝ) :
    |profile R g t y| ≤ 5*R/8 := by
  rw [profile,abs_neg]
  linarith only [translate_bound hg ht (2*R-y),he]

theorem profile_levels (hg : Simple R e g) (t : ℝ) :
    ∃ η s : ℝ, |η| = 1 ∧ |s| ≤ 4*e ∧ ∀ y : ℝ, profile R g t y =
      (if η*(y-2*R) < 2*R/3 then 0 else s) + if y ∈ Ioo R (3*R) then t else 0 := by
  obtain ⟨η,s,hη,hs,h⟩ := hg
  refine ⟨-η,-s,by rw [abs_neg,hη],by rw [abs_neg]; exact hs,?_⟩
  intro y
  rw [profile,translate,h,show -η*(y-2*R) = η*(2*R-y) by ring]
  have hi : |2*R-y| < R ↔ y ∈ Ioo R (3*R) := by
    rw [abs_lt,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  simp only [hi]
  split_ifs <;> ring

theorem flat_left (hR : 0 < R) (hg : Simple R e g) (t : ℝ) :
    ∃ s, ∀ y ∈ Ioo (0:ℝ) R, profile R g t y = s := by
  obtain ⟨η,s,hη,_,h⟩ := profile_levels hg t
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hη
  rcases hη with rfl|rfl
  · refine ⟨0,fun y hy => ?_⟩
    rw [h,ite_eq_right (show y ∉ Ioo R (3*R) from fun hz => not_lt_of_ge hy.2.le hz.1),
      add_zero,ite_eq_left (by linarith only [hy.2,hR] : 1*(y-2*R) < 2*R/3)]
  refine ⟨s,fun y hy => ?_⟩
  rw [h,ite_eq_right (show y ∉ Ioo R (3*R) from fun hz => not_lt_of_ge hy.2.le hz.1),
    add_zero,ite_eq_right (by linarith only [hy.2,hR] : ¬ -1*(y-2*R) < 2*R/3)]

theorem flat_right (hR : 0 < R) (hg : Simple R e g) (t : ℝ) :
    ∃ s, ∀ y ∈ Ioo (3*R) (4*R), profile R g t y = s := by
  obtain ⟨η,s,hη,_,h⟩ := profile_levels hg t
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hη
  rcases hη with rfl|rfl
  · refine ⟨s,fun y hy => ?_⟩
    rw [h,ite_eq_right (show y ∉ Ioo R (3*R) from fun hz => not_lt_of_ge hy.1.le hz.2),
      add_zero,ite_eq_right (by linarith only [hy.1,hR] : ¬ 1*(y-2*R) < 2*R/3)]
  refine ⟨0,fun y hy => ?_⟩
  rw [h,ite_eq_right (show y ∉ Ioo R (3*R) from fun hz => not_lt_of_ge hy.1.le hz.2),
    add_zero,ite_eq_left (by linarith only [hy.1,hR] : -1*(y-2*R) < 2*R/3)]

theorem untied (hg : Simple R e g) (t : ℝ) : UntiedFront (4*R) (profile R g t) := by
  obtain ⟨η,s,_,_,h⟩ := profile_levels hg t
  filter_upwards with y
  let z := Complex.mk (-profile R g t y) (-y)
  have he (q : ℝ) : ∀ᵐ a ∂orientation, ∀ i : Sweep.Site, i ≠ 0 →
      (z + rotation a (embed i)).re ≠ -q := by
    simpa using ae_avoid_line z 1 0 (-q) (.inl one_ne_zero)
  filter_upwards [he (0+0),he (0+t),he (s+0),he (s+t)] with a h₁ h₂ h₃ h₄ i hi _
  intro _
  change (z + rotation a (embed i)).re ≠ -profile R g t (-(z + rotation a (embed i)).im)
  rw [h]
  split_ifs <;> first | exact h₁ i hi | exact h₂ i hi | exact h₃ i hi | exact h₄ i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end

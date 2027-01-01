module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine finite polynomial costs and rapid errors on a common logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale

open Filter Real Meet
variable {l : Filter ℕ} {a F G : ℕ → ℝ} {c d D B : ℝ} {k N m M : ℕ}

def Bounded (l : Filter ℕ) (a F : ℕ → ℝ) : Prop :=
  ∃ d ≥ (0:ℝ), ∀ᶠ s in l, 0 ≤ F s ∧ F s ≤ exp (d*window a s)

def Rapid (l : Filter ℕ) (a F : ℕ → ℝ) : Prop :=
  ∀ d ≥ (0:ℝ), ∀ᶠ s in l, 0 ≤ F s ∧ F s ≤ exp (-(d*window a s))

theorem constant (ha : PositiveScale l a) (hc : 0 ≤ c) :
    Bounded l a (fun _ => c) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [ha.window_top.eventually_ge_atTop c] with s hs
  rw [one_mul]
  exact ⟨hc,by linarith only [hs,add_one_le_exp (window a s)]⟩

theorem positive (l : Filter ℕ) (a : ℕ → ℝ) (hd : 0 ≤ d) :
    Bounded l a (fun s => exp (d*window a s)) :=
  ⟨d,hd,.of_forall fun _ => ⟨(exp_pos _).le,le_rfl⟩⟩

theorem Bounded.mul (h : Bounded l a F) (g : Bounded l a G) :
    Bounded l a (fun s => F s*G s) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨c,hc,g⟩ := g
  refine ⟨d+c,add_nonneg hd hc,?_⟩
  filter_upwards [h,g] with s hs gs
  rw [add_mul,exp_add]
  exact ⟨mul_nonneg hs.1 gs.1,mul_le_mul hs.2 gs.2 gs.1 (exp_pos _).le⟩

theorem Bounded.pow (h : Bounded l a F) (k : ℕ) : Bounded l a (fun s => F s^k) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨k*d,by positivity,?_⟩
  filter_upwards [h] with s hs
  rw [mul_assoc,exp_natCast_mul]
  exact ⟨pow_nonneg hs.1 _,pow_le_pow_left₀ hs.1 hs.2 _⟩

theorem Bounded.add (h : Bounded l a F) (g : Bounded l a G) (ha : PositiveScale l a) :
    Bounded l a (fun s => F s+G s) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨c,hc,g⟩ := g
  refine ⟨d+c+1,by positivity,?_⟩
  filter_upwards [h,g,ha.large] with s hs gs hl
  have h₀ := zero_le_one.trans hl
  have ht : 2 ≤ exp (window a s) := by linarith [add_one_le_exp (window a s)]
  refine ⟨add_nonneg hs.1 gs.1,?_⟩
  rw [add_mul,one_mul,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [mul_two]
  exact add_le_add (hs.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hc) h₀))) (gs.2.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd) h₀)))

theorem Rapid.bounded (h : Rapid l a F) : Bounded l a F :=
  ⟨0,le_rfl,by simpa only [zero_mul,neg_zero] using h 0 le_rfl⟩

theorem Rapid.mul (h : Rapid l a F) (g : Bounded l a G) : Rapid l a (fun s => F s*G s) := by
  obtain ⟨c,hc,g⟩ := g
  intro d hd
  filter_upwards [h (d+c) (add_nonneg hd hc),g] with s hs gs
  refine ⟨mul_nonneg hs.1 gs.1,(mul_le_mul hs.2 gs.2 gs.1 (exp_pos _).le).trans_eq ?_⟩
  rw [← exp_add]
  ring_nf

theorem Bounded.times (h : Bounded l a F) (g : Rapid l a G) : Rapid l a (fun s => F s*G s) := by
  simpa only [mul_comm] using g.mul h

theorem Rapid.add (h : Rapid l a F) (g : Rapid l a G) (ha : PositiveScale l a) :
    Rapid l a (fun s => F s+G s) := by
  intro d hd
  filter_upwards [h (d+1) (by positivity),g (d+1) (by positivity),ha.large] with s hs gs hl
  have ht : 2 ≤ exp (window a s) := by linarith [add_one_le_exp (window a s)]
  refine ⟨add_nonneg hs.1 gs.1,(add_le_add hs.2 gs.2).trans ?_⟩
  rw [← mul_two]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale
end

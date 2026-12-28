module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Definition
public import UniqueCFT.Geometry.Pulse.LineBoostCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common boost of the entire row. Each projected rectangle has
a buffer of width d facing both the retreated lower exterior and the
earlier members of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Wedge Set

def factor (d : ℝ) := 2 / (2 + 4 * d)

def height (D d : ℝ) := D / factor d

def gap (D d : ℝ) := 4 * (height D d + d)

def margin (D d : ℝ) := 1 + 2 * (2 / factor d) + height D d

def depth (d : ℝ) := (2 / factor d) / factor d

def target (D W d x : ℝ) :=
  lineBox (x - height D d) (-height D d) (W + 2 * height D d) (height D d)

def outer (D W d x : ℝ) :=
  (closure (lineBox (x - height D d - d) (-height D d - d)
    (W + 2 * height D d + 2 * d) (height D d + 2 * d)))ᶜ

def probe (D W d x : ℝ) := boost (factor d) '' develop (lineBox x (-D) W D)

variable {D W d x y L : ℝ} {u : Rail.Pair L}

theorem factor_pos (hd : 0 < d) : 0 < factor d := by unfold factor; positivity

theorem height_pos (hD : 0 < D) (hd : 0 < d) : 0 < height D d :=
  div_pos hD (factor_pos hd)

theorem gap_pos (hD : 0 < D) (hd : 0 < d) : 0 < gap D d :=
  mul_pos (by norm_num) (add_pos (height_pos hD hd) hd)

theorem margin_pos (hD : 0 < D) (hd : 0 < d) : 0 < margin D d := by
  have ht := height_pos hD hd
  have hr := factor_pos hd
  unfold margin
  positivity

theorem depth_pos (hd : 0 < d) : 0 < depth d :=
  div_pos (div_pos two_pos (factor_pos hd)) (factor_pos hd)

/-- The cost of a gap divided by d is bounded before d is chosen. -/
theorem gap_le (hD : 0 < D) (hd : 1 ≤ d) : gap D d ≤ 4 * (3 * D + 1) * d := by
  have ht : height D d = D * (1 + 2 * d) := by
    rw [height, factor, div_div_eq_mul_div]
    ring
  rw [gap, ht]
  linarith only [le_mul_of_one_le_right hD.le hd]

theorem projection (hD : 0 < D) (hd : 0 < d) (W x : ℝ) :
    probe D W d x ⊆ develop (target D W d x) := by
  have hr := factor_pos hd
  have hr' : factor d ≤ 1 := (div_le_one (by positivity : 0 < 2 + 4 * d)).mpr
    (le_add_of_nonneg_right (by positivity))
  have h := line_boost_box (x := x - D / factor d) (M := x) hD hr hr'
    (sub_add_cancel x _).le (W + 2 * x)
  rw [add_sub_cancel_right, show W + 2 * x - 2 * (x - D / factor d) =
    W + 2 * (D / factor d) by ring] at h
  exact h

theorem lower (hd : 0 < d)
    (hflat : u ≤ Rail.flat u.val.length)
    (hdeep : ∀ y, 1 ≤ y → y ≤ L - 1 → 2 + depth d ≤ u.val.k y)
    (hx : margin D d ≤ x) (hx' : x + W ≤ L - margin D d) :
    boost (factor d) '' u.val.lower ⊆ develop (outer D W d x) := by
  have hr := factor_pos hd
  have hw : d < 2 / factor d := by
    rw [factor, div_div_cancel₀ two_ne_zero]
    linarith only [hd]
  have he : 2 / factor d ≤ factor d * depth d :=
    (mul_div_cancel₀ _ hr.ne').ge
  have h := line_boost_lower hr hw he u.val (fun b => hflat.2 b) hdeep (height D d)
  refine h.trans (develop_mono (compl_subset_compl.mpr (closure_mono ?_)))
  rintro z ⟨h₁, h₂, h₃, h₄⟩
  unfold margin at hx hx'
  exact ⟨by linarith only [h₁, hx], by linarith only [h₂, hx'], h₃, h₄⟩

theorem earlier (hD : 0 < D) (hd : 0 < d) (hxy : y + W + gap D d ≤ x) :
    probe D W d y ⊆ develop (outer D W d x) := by
  refine (projection hD hd W y).trans (develop_mono ?_)
  intro z hz he
  have hl : x - height D d - d ≤ z.re :=
    closure_minimal (s := lineBox (x - height D d - d) (-height D d - d)
      (W + 2 * height D d + 2 * d) (height D d + 2 * d)) (t := {w : ℂ | x - height D d - d ≤ w.re})
      (fun w hw => hw.1.le) (isClosed_le continuous_const Complex.continuous_re) he
  unfold gap at hxy
  linarith only [hl, hz.2.1, hxy, height_pos hD hd, hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
end

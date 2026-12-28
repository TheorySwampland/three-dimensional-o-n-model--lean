module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation on the physical support of an interior move. Far
parameters are controlled by the original quadratic margin. For near
parameters both coordinates lie in the preceding active region. If
they avoid both marked sets the original fast pieces suffice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short Set

variable {L ε η T B m x y z : ℝ} {i v : Rails 2 L} {J n : ℕ} {r : ℤ}

theorem Marks.offset_succ (B : ℝ) (n : ℕ) :
    offset B (n + 1) = offset B n + B := by
  simp only [offset, Nat.cast_succ]
  ring

namespace Schedule

variable (s : Schedule T η B r J)

include s in
theorem previous (hn : n + 1 ≤ J) (hx : Marks.offset B (n + 1) ≤ depth L x)
    (hy : |y - x| ≤ 2 * (Layer.span (n + 1) / η))
    (hz : |y - z| ≤ 2 * T + Layer.span (n + 1) / η) :
    Marks.offset B n + Layer.span n ≤ depth L y ∧
      Marks.offset B n + Layer.span n ≤ depth L z := by
  have hr := s.reserve _ hn
  have h₁ := depth_sub L x y
  rw [abs_sub_comm] at h₁
  rw [Marks.offset_succ] at hx
  have h₂ := depth_sub L y z
  have h₃ := div_pos (Layer.span_pos (n + 1)) s.fraction
  constructor <;> linarith only [h₁, h₂, h₃, hx, hy, hz, hr, span_succ n,
    Layer.span_pos n, s.period]

include s in
theorem physical (hn : n ≤ J) (hx : Marks.offset B n ≤ depth L x) :
    Layer.width r n ≤ depth L x := by
  have hm : B ≤ Marks.offset B n :=
    le_mul_of_one_le_left s.length.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (s.narrow n).trans ((le_add_of_nonneg_left (add_nonneg
    (mul_nonneg two_pos.le s.period.le)
    (mul_nonneg (by norm_num) (div_pos (Layer.span_pos n) s.fraction).le))).trans
      ((s.reserve n hn).trans (hm.trans hx)))

end Schedule

namespace Repeated

variable (a : Repeated i T ε η m) (s : Schedule T η B r J)

private theorem far_parameter (n : ℕ) (p q : ℝ) (h : Layer.span n / η ≤ |p - q|) :
    height n / 128 ≤ i.k (a.tracks.bottom.coord q) - i.g (a.tracks.top.coord p) +
      (a.tracks.top.coord p - a.tracks.bottom.coord q) ^ 2 / 2 := by
  have he := a.tracks.top.fraction
  have hw := (div_le_iff₀ he).mp h
  have hs := pow_le_pow_left₀ (Layer.span_pos n).le hw 2
  rw [mul_pow, sq_abs, span_square] at hs
  have he' : η ^ 2 ≤ η := by
    rw [pow_two]
    exact mul_le_of_le_one_right he.le a.tracks.top.slow
  linarith only [hs, mul_le_mul_of_nonneg_left he' (sq_nonneg (p - q)),
    a.tracks.gap p q, height_pos n]

private theorem near_parameter (n : ℕ) (p q : ℝ) (h : |p - q| ≤ Layer.span n / η) :
    |a.tracks.top.coord p - a.tracks.bottom.coord q| ≤ 2 * T + Layer.span n / η := by
  have hp := abs_le.mp (a.shift_top p)
  have hq := abs_le.mp (a.shift_bottom q)
  exact abs_le.mpr ⟨by linarith only [hp.1, hq.2, (abs_le.mp h).1],
    by linarith only [hp.2, hq.1, (abs_le.mp h).2]⟩

private theorem active (hB : 0 < B) (n : ℕ)
    (hy : Marks.offset B n + Layer.span n ≤ depth L y) :
    y ∈ Icc 0 L := by
  have ho : 0 ≤ Marks.offset B n := by unfold Marks.offset; positivity
  obtain ⟨h₀, h₁⟩ := le_depth.mp ((add_nonneg ho (Layer.span_pos n).le).trans hy)
  exact ⟨h₀, sub_nonneg.mp h₁⟩

private theorem raised (b : Marks L T ε) (hB : 0 < B) (n : ℕ)
    (hy : Marks.offset B n + Layer.span n ≤ depth L y)
    (hr : b.distance y ≤ Layer.span (n + 1)) :
    height (n + 1) / 128 ≤ b.paid hB (n + 1) y := by
  rw [span_succ] at hr
  rw [Marks.paid_succ, b.full hB n hy hr, Sweep.height_succ]
  linarith only [b.paid_nonneg hB n y, height_pos n]

private theorem near_gap (hn : n + 1 ≤ J) (hx : Marks.offset B (n + 1) ≤ depth L x)
    (hy : |y - x| ≤ 2 * (Layer.span (n + 1) / η))
    (hz : |y - z| ≤ 2 * T + Layer.span (n + 1) / η)
    (h₀ : 0 ≤ i.k z - i.g y + (y - z) ^ 2 / 2) :
    height (n + 1) / 128 ≤ i.k z - i.g y + (y - z) ^ 2 / 2 +
      a.top.paid s.length (n + 1) y + a.bottom.paid s.length (n + 1) z := by
  obtain ⟨hy', hz'⟩ := s.previous hn hx hy hz
  have ht := a.top.paid_nonneg s.length (n + 1) y
  have hb := a.bottom.paid_nonneg s.length (n + 1) z
  rcases le_or_gt (a.top.distance y) (Layer.span (n + 1)) with h | h
  · linarith only [raised _ s.length n hy' h, h₀, hb]
  rcases le_or_gt (a.bottom.distance z) (Layer.span (n + 1)) with h' | h'
  · linarith only [raised _ s.length n hz' h', h₀, ht]
  have hf := a.far _ (Layer.span_pos _) y (active s.length n hy') z (active s.length n hz') h h'
  rw [span_square] at hf
  linarith only [hf, ht, hb, height_pos (n + 1)]

/-- The required room holds on every changed point of this side.
The same lemma will be applied to the reflected pair. -/
theorem room (hn : n ≤ J)
    (ht : ∀ y, i.g y - v.g y = a.top.paid s.length n y)
    (hb : ∀ y, v.k y - i.k y = a.bottom.paid s.length n y)
    (hx : x ∈ tsupport (a.top.shift s.length n).val) :
    Room v 128 (Layer.width r n) (height n) x := by
  have hd := a.top.support s.length n hx
  have hp := Schedule.width_pos r n
  refine a.tracks.room hp (s.high n) (s.square n) (s.physical hn hd) ?_ ?_
  · intro y z
    rw [ht, ht]
    refine (a.top.paid_lip s.length n y z).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [← slope_ratio]
    exact div_le_div_of_nonneg_left (height_pos n).le hp (s.narrow n)
  intro p q hpx
  let y := a.tracks.top.coord p
  let z := a.tracks.bottom.coord q
  change height n / 128 ≤ v.k z - v.g y + (y - z) ^ 2 / 2
  have hf : 7 * 2 / 8 ≤ i.k z - i.g y + (y - z) ^ 2 / 2 :=
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg s.fraction.le
      (sq_nonneg (p - q))) two_pos.le)).trans (a.tracks.gap p q)
  have hu := a.top.paid_nonneg s.length n y
  have hl := a.bottom.paid_nonneg s.length n z
  rcases le_total (Layer.span n / η) |p - q| with hg | hg
  · have hw : height n / 128 ≤ i.k z - i.g y + (y - z) ^ 2 / 2 :=
      a.far_parameter n p q hg
    linarith only [hw, ht y, hb z, hu, hl]
  have hy : |y - x| ≤ 2 * (Layer.span n / η) := by
    have hy' := (a.tracks.top.distance p (a.tracks.top.coord.symm x)).2
    rw [OrderIso.apply_symm_apply] at hy'
    exact hy'.trans (mul_le_mul_of_nonneg_left
      (hpx.trans (div_le_div_of_nonneg_right (s.narrow n) s.fraction.le)) two_pos.le)
  have hz : |y - z| ≤ 2 * T + Layer.span n / η := a.near_parameter n p q hg
  cases n with
  | zero =>
    have hh : height 0 = 2 := by norm_num [height]
    linarith only [hh, hf, ht y, hb z, hu, hl]
  | succ n =>
    have hs := a.near_gap s hn hd hy hz (by linarith only [hf])
    linarith only [hs, ht y, hb z]

end Repeated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

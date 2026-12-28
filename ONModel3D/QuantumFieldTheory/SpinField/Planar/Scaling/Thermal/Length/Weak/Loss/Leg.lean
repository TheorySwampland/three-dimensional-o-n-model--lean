module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Pair

/-! The mean loss of a two-point insertion before the first visit
to the field vertex. The right side uses a pair of exchanged ordinary
responses with the field removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal

namespace Loss

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {p q : I → ℝ} {b : I}

def leg (p : I → ℝ) (a b i j : I) : ℝ≥0∞ :=
  enter G p a (· = b) (fun k r =>
    ENNReal.ofReal (response G r k b) *
      ENNReal.ofReal (response G p i j - response G r i j))

theorem leg_add (hp : 0 ≤ p) (a b i j : I) :
    leg G p a b i j + after G p a b i j =
      ENNReal.ofReal (response G p i j) * ENNReal.ofReal (response G p a b) := by
  let R (k : I) (r : I → ℝ) := ENNReal.ofReal (response G r k b)
  let F (k : I) (r : I → ℝ) := R k r * ENNReal.ofReal (response G p i j - response G r i j)
  let H (k : I) (r : I → ℝ) := R k r * ENNReal.ofReal (response G r i j)
  have hr (k : I) : Measurable (R k) := (continuous_response G k b).measurable.ennreal_ofReal
  have hf (k : I) : Measurable (F k) :=
    (hr k).mul (continuous_const.sub (continuous_response G i j)).measurable.ennreal_ofReal
  have hh (k : I) : Measurable (H k) :=
    (hr k).mul (continuous_response G i j).measurable.ennreal_ofReal
  have he (k : I) (r : I → ℝ) (hu : r ≤ p) :
      F k r + H k r = ENNReal.ofReal (response G p i j) * R k r := by
    unfold F H
    rw [← mul_add, ← ENNReal.ofReal_add (sub_nonneg.mpr (response_mono G hu i j))
      (response_nonneg ..),sub_add_cancel,mul_comm]
  rw [leg,after,← enter_add G hf hh, ← end_mass G hp a b, ← enter_mul G _ hr]
  exact le_antisymm
    (enter_mono G hp fun k _ r _ hu _ => (he k r hu).le)
    (enter_mono G hp fun k _ r _ hu _ => (he k r hu).ge)

theorem leg_finite (hp : 0 ≤ p) (a b i j : I) : leg G p a b i j ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ((le_add_of_nonneg_right (show 0 ≤ after G p a b i j from zero_le)).trans_eq (leg_add G hp a b i j))

theorem leg_real (hp : 0 ≤ p) (a b i j : I) :
    (leg G p a b i j).toReal + (after G p a b i j).toReal =
      response G p i j * response G p a b := by
  rw [← ENNReal.toReal_add (leg_finite G hp a b i j) (after_finite G hp a b i j), leg_add G hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (response_nonneg ..),ENNReal.toReal_ofReal (response_nonneg ..)]

theorem pair_real (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ y, y ≠ b → q y = 1)
    (a i j : I) :
    Sector.residual G p (Pi.single i 1 + Pi.single a 1) (Pi.single b 1 + Pi.single j 1) ≤
      (after G p a b i j).toReal + response G p i b * response G (q*p) a j := by
  have hx := after_finite G hp a b i j
  have hy : ENNReal.ofReal (response G p i b) * ENNReal.ofReal (response G (q*p) a j) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
    (first_pair G hp hq hQ ht a i j)
  rwa [ENNReal.toReal_ofReal (Sector.residual_nonneg ..), ENNReal.toReal_add hx hy,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (response_nonneg ..),
    ENNReal.toReal_ofReal (response_nonneg ..)] at h

theorem leg_bound (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ y, y ≠ b → q y = 1)
    (a i j : I) :
    2 * (leg G p a b i j).toReal ≤
      response G p i b * response G (q*p) a j + response G p j b * response G (q*p) a i := by
  have h := (two_pair G p a b i j).trans (add_le_add
    (pair_real G hp hq hQ ht a i j) (pair_real G hp hq hQ ht a j i))
  have he : after G p a b j i = after G p a b i j := by
    unfold after
    simp_rw [response_comm G _ j i]
  rw [he] at h
  linarith only [h, leg_real G hp a b i j]

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

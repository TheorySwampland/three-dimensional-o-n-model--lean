module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeCoupling
import Mathlib.Tactic.Linarith

/-! Monotonicity of the radial coefficients in
embedding/association/longitudinal.md, lines 48–64, and
continuity/small.md, lines 87–96. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Critical.AxialComparison
open scoped unitInterval

variable {V : Type} (i : V) {a : (V → I) → ℝ} {ε : ℝ}

theorem monotone_clip (hε : 0 < ε) :
    Monotone (fun u : V → I => min 1 ((u i).val / ε)) :=
  fun _ _ huv => min_le_min le_rfl (div_le_div_of_nonneg_right (huv i) hε.le)

theorem clip_nonneg (hε : 0 < ε) (u : V → I) : 0 ≤ min 1 ((u i).val / ε) :=
  le_min zero_le_one (div_nonneg (u i).property.1 hε.le)

private theorem remainder_eq (hε : 0 < ε) (r : ℝ) :
    r - ε * min 1 (r / ε) = max (r - ε) 0 := by
  rw [mul_min_of_nonneg _ _ hε.le, mul_one, mul_div_cancel₀ r hε.ne']
  rcases le_total ε r with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]

theorem monotone_remainder (hε : 0 < ε) :
    Monotone (fun u : V → I => (u i).val - ε * min 1 ((u i).val / ε)) := by
  intro u v huv
  simp only [remainder_eq hε]
  exact max_le_max (sub_le_sub (huv i) le_rfl) le_rfl

theorem remainder_nonneg (hε : 0 < ε) (u : V → I) :
    0 ≤ (u i).val - ε * min 1 ((u i).val / ε) := by
  rw [remainder_eq hε]
  exact le_max_right _ _

/-- Split the complementary amplitude into two increasing pieces.
The part multiplied by the conditional mean and the unused part
then both have decreasing contributions to the deficit from one. -/
private theorem monotone_split (ha : Monotone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    {f g : (V → I) → ℝ} (hf : Monotone f) (hg : Monotone g) (hn : ∀ u, 0 ≤ f u)
    (hs : ∀ u, f u + g u = (u i).val) :
    Monotone (fun u => (u i).val + f (otherBlock u) * a u) := by
  intro u v huv
  have ht := antitone_otherBlock huv
  have hm := mul_le_mul (hf ht) (sub_le_sub_left (ha huv) 1)
    (sub_nonneg.mpr (hb v).2) (hn _)
  have hu : f (otherBlock u) + g (otherBlock u) = 1 - (u i).val := hs _
  have hv : f (otherBlock v) + g (otherBlock v) = 1 - (v i).val := hs _
  dsimp only
  linarith only [hm, hg ht, hu, hv]

theorem monotone_plus (ha : Monotone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun u => (u i).val + (1 - (u i).val) * a u) :=
  monotone_split i ha hb (f := fun u => (u i).val) (g := fun _ => 0)
    (fun _ _ huv => huv i) monotone_const (fun u => (u i).property.1) (fun _ => add_zero _)

theorem monotone_low (ha : Monotone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) :
    Monotone (fun u => (u i).val + (ε * min 1 ((1 - (u i).val) / ε)) * a u) :=
  monotone_split i ha hb (f := fun u => ε * min 1 ((u i).val / ε))
    (fun _ _ huv => mul_le_mul_of_nonneg_left (monotone_clip i hε huv) hε.le)
    (monotone_remainder i hε) (fun u => mul_nonneg hε.le (clip_nonneg i hε u))
    (fun _ => add_sub_cancel _ _)

theorem monotone_high (ha : Monotone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) :
    Monotone (fun u => (u i).val + ((1 - (u i).val) - ε * min 1 ((1 - (u i).val) / ε)) * a u) :=
  monotone_split i ha hb (g := fun u => ε * min 1 ((u i).val / ε))
    (monotone_remainder i hε)
    (fun _ _ huv => mul_le_mul_of_nonneg_left (monotone_clip i hε huv) hε.le)
    (remainder_nonneg i hε) (fun _ => sub_add_cancel _ _)

theorem monotone_minus (ha : Antitone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun u => (u i).val - (u i).val * a u) := by
  intro u v huv
  simpa only [mul_sub, mul_one] using
    mul_le_mul (show (u i).val ≤ (v i).val from huv i) (sub_le_sub_left (ha huv) 1)
      (sub_nonneg.mpr (hb u).2) (v i).property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

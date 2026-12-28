module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summable prices at one double center. Only the magnetic
time with one prescribed physical endpoint and the erased one-mark
line are needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average Trail
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Relative.Weak (State)
open Component (between)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
    {D : Finset Site} {P : Site → V} {C u f M : ℝ}

/-- The input controls one erased line and one line ending in a field
for each ordinary starting point. -/
structure Row (P : Site → V) (D : Finset Site) (C u f M : ℝ) : Prop where
  nonempty : D.Nonempty
  cost : 1 ≤ C
  density : 0 < u
  field : 0 ≤ f
  price : 0 ≤ M
  small : 4*C*f^2 ≤ u
  magnet : ∀ z : ↥D, R.moment (P z) 1 ≤ f
  lower : ∀ z : ↥D, D.card * u ≤ C * ∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y
  upper : ∀ z : ↥D, (∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y) ≤ C * D.card * u
  site : ∀ y : ↥D, (∑ z : ↥D, fromSite R (P y) (time (P z))) ≤ f * M
  erased : ∀ x y : ↥D,
    (∑ z : ↥D, between (erase R) (P x) [P z] (P y)
      (partition (erase R)) full / (erase R).Z 1) ≤
        C * M * ((State.ofGraph R.base 1 P).pair x y + C * u)

namespace Row

variable {R} (h : Row R P D C u f M)
include h

theorem square : f^2 ≤ u :=
  (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [h.cost] : 1 ≤ 4*C)).trans h.small

theorem ordinary (x : ↥D) :
    sample R D P 1 (evaluation (P x)) ≤ (C+1) * u * D.card := by
  have hb (y : ↥D) : R.read (evaluation (P x) / evaluation (P y)) ≤
      (State.ofGraph R.base 1 P).pair x y + u := by
    rw [pair_eq]
    exact (ordinary_upper R _ _).trans (add_le_add le_rfl
      ((mul_le_mul (h.magnet x) (h.magnet y) (R.read_nonneg _) h.field).trans
        (by rw [← sq]; exact h.square)))
  rw [sample_one]
  refine (Finset.sum_le_sum fun y _ => hb y).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  linarith only [h.upper x]

theorem double : (∑ z : ↥D, R.moment (P z) 2) ≤ 2 * M := by
  have he := field_first R (zero_le_one.trans h.cost) h.density h.field h.small
    h.nonempty h.magnet h.lower h.site
  simp only [Trail.first,← Finset.mul_sum] at he
  have hs : 16*C * (f^2/u) ≤ 4 := by
    rw [← mul_div_assoc,div_le_iff₀ h.density]
    linarith only [h.small]
  linarith only [he,mul_le_mul_of_nonneg_right hs h.price]

theorem one (x : ↥D) :
    (∑ z : ↥D, R.read (evaluation (P z)^2 / evaluation (P x))) ≤ 4*f*M := by
  refine (Finset.sum_le_sum fun (z : ↥D) _ => leg_le R (P z) (P x)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have he := mul_le_mul (h.magnet x) h.double (Finset.sum_nonneg fun _ _ => R.read_nonneg _) h.field
  linarith only [he,h.site x]

theorem two (x y : ↥D) :
    (∑ z : ↥D, R.read (evaluation (P z)^2 / (evaluation (P x) * evaluation (P y)))) ≤
      2*C*M * ((State.ofGraph R.base 1 P).pair x y + C*u) + 6*u*M := by
  refine (Finset.sum_le_sum fun (z : ↥D) _ => pair_upper R (P x) (P y) (P z)).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  have he := mul_le_mul (h.magnet y) (h.site x)
    (Finset.sum_nonneg fun _ _ => fromSite_nonneg R _ (time_nonneg _)) h.field
  have hw := mul_le_mul (h.magnet x) (h.one y) (Finset.sum_nonneg fun _ _ => R.read_nonneg _) h.field
  linarith only [he,hw,h.erased x y,mul_le_mul_of_nonneg_right h.square h.price]

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end

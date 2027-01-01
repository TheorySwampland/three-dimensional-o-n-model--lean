module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Survey.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Scale
import Mathlib.Tactic.Positivity

/-! One exponential allowance controls the entire relative density, the moment hypotheses for the short potential, and the final exterior quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey

open Filter Finset Real Reference Meet
open Meet.Taylor (table)
open Shift.Scale (Bounded radius panel factor)
open Recovery.Letter (Word)
open Actual.Update (Layers)
open Word.Survey (Sheet innerSheet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open PowerSeries WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {l g : Filter ℕ} {a w J : ℕ → ℝ} {T : ℕ → ℕ}
    {s n N k B j r : ℕ} {i : ℤ} {x : X}
    {H : ℕ → Layers A} {D L E M : ℝ}

open Shift.Scale (constant positive bounded_radius simultaneous)

theorem put (ha : PositiveScale l a) {f h : ℕ → ℝ}
    (hf : Bounded l a f) (hh : Bounded l a h) (n : ℕ) :
    Bounded l a (fun s => (1+f s)^n*(f s*h s)) :=
  (((constant ha zero_le_one).add hf ha).pow n).mul (hf.mul hh)

theorem allowance_bound (ha : PositiveScale l a) {f : ℕ → ℝ}
    (hf : Bounded l a f) (k B : ℕ) :
    Bounded l a (fun s => Ancestor.allowance k (radius a B s) (f s)) := by
  have hm := Cut.boxes ha (bounded_radius ha B)
  have hv := put ha (constant ha (Nat.cast_nonneg (k+1))) hf (2*(k*4))
  have hw := put ha hm hf (k*(k*(2*(k*4))))
  exact (constant ha (by unfold Ancestor.fee;positivity : 0 ≤ Ancestor.fee k (k*4))).mul
    (hv.add ((constant ha (by positivity : (0:ℝ) ≤ ((k:ℝ)+2)^(k*(2*(k*4))))).mul hw) ha)

theorem charge (ha : PositiveScale l a) (hM : 0 ≤ M) (k B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, 1 ≤ factor a C s ∧ factor a M s ≤ factor a C s ∧
      Ancestor.allowance k (radius a B s) (factor a M s) ≤ factor a C s := by
  have hf := positive l a hM
  obtain ⟨D,hD,h⟩ := simultaneous ha hf (allowance_bound ha hf k B)
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [ha.large,h] with s hs he
  have hm := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
    D ≤ D+1) (zero_le_one.trans hs))
  exact ⟨one_le_exp (mul_nonneg (by positivity) (zero_le_one.trans hs)),
    he.1.trans hm,he.2.trans hm⟩

theorem precision (ha : PositiveScale l a) (hL : 0 ≤ L) (k : ℕ) :
    ∃ P : ℕ, ∀ᶠ s in l, a s^P+factor a L s*a s^P ≤ a s^k := by
  obtain ⟨P,hP⟩ := ((constant ha zero_le_one).add (positive l a hL) ha).spend ha k
  refine ⟨P,?_⟩
  filter_upwards [hP,ha.pos,ha.zero.eventually_le_const zero_lt_one] with s hs hp hu
  rw [add_mul,one_mul] at hs
  exact hs.trans ((Lattice.accuracy hp (k+1)).trans
    (pow_le_pow_of_le_one hp.le hu (Nat.le_succ k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end

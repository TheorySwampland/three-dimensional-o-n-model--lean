module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Survey.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Uniform


/-! Place the full density moments at the requested radius, using one larger logarithmic window only to cover the factor four in the sheet size. -/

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

variable (ha : PositiveScale l a) (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (hz : BaseRow l T p U) (hd : Integrability.Whole l a T p U)
include ha hp hz hd

theorem whole (k B r : ℕ) (hr : 0 < r) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
      i.natAbs ≤ T s → (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
      ∀ j ≤ k, Moment (table (p s i) (hp s i) (box (panel a B s))) r
        (factor a C s) (fun y => coeff j (relative (p s i) (U i) s x (box (panel a B s)) y)) := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    unfold BaseRow at hz
    filter_upwards [hz] with s hs i _ h₁ h₂ x _ j hj
    refine Moment.uniform _ _ (exp_pos _).le ?_
    intro y
    rw [Nat.eq_zero_of_le_zero hj,relative_coeff,hs _ h₁ h₂ _ _ _,div_self (hp _ _ _ _).ne',
      abs_one,factor,zero_mul,exp_zero]
  | succ k ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨C,hC,h'⟩ := hd k r (B+1)
    refine ⟨max D C,hD.trans (le_max_left ..),?_⟩
    filter_upwards [ha.large,h,h',extend_window ha B] with s hs h h' he i hi h₁ h₂ x hx j hj
    have hm {d : ℝ} (hd : d ≤ max D C) : factor a d s ≤ factor a (max D C) s :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs))
    rcases hj.eq_or_lt with rfl|hj
    · refine ⟨(exp_pos _).le,?_⟩
      have ht := h' i (wider_offset hs hi) h₁ h₂ (panel a B s) (test_sheet he).1 _ Subset.rfl
        (fun _ => x) (fun _ => hx)
      simp only [relative_coeff]
      have hv : 1 ≤ factor a (max D C) s :=
        one_le_exp (mul_nonneg (hD.trans (le_max_left ..)) (zero_le_one.trans hs))
      exact ht.trans ((hm (le_max_right ..)).trans (le_self_pow₀ hv hr.ne'))
    exact (h i hi h₁ h₂ x hx j (Nat.le_of_lt_succ hj)).mono (hm (le_max_left ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end

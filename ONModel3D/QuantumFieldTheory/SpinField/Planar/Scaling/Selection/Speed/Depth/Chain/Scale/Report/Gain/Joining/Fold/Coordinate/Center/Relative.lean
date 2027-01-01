module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the existing entire-sheet density moment for the moving relative jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

open PowerSeries

theorem relative_bound {p : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {T : ℕ → ℕ} (ha : PositiveScale l a) (hp : ∀ s i S y, 0 < entries (p s i) S y)
    (hz : BaseRow l T p U) (hd : Integrability.Whole l a T p U) (B k : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    i.natAbs ≤ T s → (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
      BoundedJet (table (p s i) (hp s i) (box (panel a (B+1) s))) k 2 (exp (D*window a s))
        (relative (p s i) (U i) s x (box (panel a (B+1) s))) := by
  obtain ⟨d,hd,h⟩ := row_bound ha hp hz hd (B+1+1) k
  refine ⟨d+1,by positivity,?_⟩
  unfold WholeAt at h
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (k:ℝ),extend_window ha (B+1),h]
    with s hs hk hN ht i hi h₁ h₂ x hx
  have hv := ht i (wider_offset hs (wider_offset hs hi)) h₁ h₂ (panel a (B+1) s)
    (test_sheet hN).1 _ Subset.rfl x hx
  have hw : (k+1:ℝ)*exp (d*window a s) ≤ exp ((d+1)*window a s) := by
    rw [add_mul d 1,one_mul,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (window a s)]) (exp_pos _).le
  refine (Marginal.Correction.stack (by decide : 0 < 2) (exp_pos _).le ?_).mono hw
  intro j hj
  refine ⟨(exp_pos _).le,?_⟩
  simp only [relative_coeff]
  refine (hv j hj).trans ?_
  have he := one_le_exp_iff.mpr (mul_nonneg hd (zero_le_one.trans hs))
  rw [pow_two]
  exact le_mul_of_one_le_right (exp_pos _).le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end

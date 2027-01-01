module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Survey.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Price
import Mathlib.Tactic.Positivity

/-! The true density pays for both the full jet pairing and the exterior quotient on the original sheet. -/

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


open Shift.Scale (constant positive simultaneous)
open UniqueCFT.Report (Law)

theorem power {Ω : Type} [Fintype Ω] {P : Law Ω} {f : Ω → ℝ}
    (h : Moment P (r+1) M f) :
    P.mean (fun y => (1+|f y|)^r) ≤ (1+M)^(r+1) := by
  have h₁ : Moment P (r+1) 1 (fun _ => 1) := Moment.uniform _ _ zero_le_one (by simp)
  have h₂ : Moment P (r+1) M (fun y => |f y|) := h.dom (fun _ => (abs_abs _).le)
  refine (P.mean_mono ?_).trans (sharp_add (Nat.succ_pos r) h₁ h₂).bound
  intro y
  simp only [abs_of_nonneg (show (0:ℝ) ≤ 1+|f y| from add_nonneg zero_le_one (abs_nonneg _))]
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_succ _)

variable (ha : PositiveScale l a) (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (hz : BaseRow l T p U) (hd : Integrability.Whole l a T p U)
include ha hp hz hd

theorem density (k B : ℕ) (hD : 0 ≤ D) :
    ∃ L ≥ (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ s in l,
      factor a D s ≤ factor a M s ∧
      ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
        i.natAbs ≤ T s → (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
        let S := box (Shift.Scale.panel a B s)
        BoundedJet (table (p s i) (hp s i) S) k 2 (factor a L s) (relative (p s i) (U i) s x S) ∧
        ∀ j ≤ k, ∑ y, entries (p s i) S y *
          (1+|U i S y s j (fun _ => x) / entries (p s i) S y|)^(2*(k*4)) ≤ factor a M s := by
  obtain ⟨u,hu,hu'⟩ := whole ha hp hz hd k B 2 (by decide)
  obtain ⟨v,hv,hv'⟩ := whole ha hp hz hd k B (2*(k*4)+1) (Nat.succ_pos _)
  obtain ⟨L,hL,h₀⟩ := (constant ha (by positivity : (0:ℝ) ≤ k+1)).mul (positive l a hu)
  obtain ⟨M,hM,h₁⟩ := simultaneous ha (positive l a hD)
    (((constant ha zero_le_one).add (positive l a hv) ha).pow (2*(k*4)+1))
  refine ⟨L,hL,M,hM,?_⟩
  filter_upwards [hu',hv',h₀,h₁] with s hu' hv' h₀ h₁
  refine ⟨h₁.1,?_⟩
  intro i hi hleft hright x hx S
  refine ⟨(Marginal.Correction.stack (by decide : 0 < 2) (exp_pos _).le
    (hu' i hi hleft hright x hx)).mono h₀.2,?_⟩
  intro j hj
  have he := (power (hv' i hi hleft hright x hx j hj)).trans h₁.2
  simp only [relative_coeff] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end

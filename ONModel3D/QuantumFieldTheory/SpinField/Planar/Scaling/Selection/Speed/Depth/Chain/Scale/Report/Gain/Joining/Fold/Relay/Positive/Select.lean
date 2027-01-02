module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend the selected readings to the full mark alphabet. Outside
the calibrated support the given scalar readings suffice. On every
retained leg the extension keeps the signed prediction unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet Reference Critical
open Layout (Readout)
open scoped Classical

variable {A : Type} {m N j k : ℕ} {p : Site} {ρ τ r : Spacing} {a χ D s B γ : ℝ}
    {f : Readout A Direction m N j ρ} {g : Readout A ℝ m N j ρ}

def select (k : ℕ) (a χ : ℝ)
    (g : Readout A ℝ m N j ρ) (f : Readout A Direction m N j ρ) :
    Readout A Direction m N j ρ := fun z o =>
  if coeff 0 (f z o) = g z o ∧ testNorm k a (f z o-C (g z o)) ≤ χ
  then f z o else C (g z o)

theorem select_zero (k : ℕ) (a χ : ℝ) (g : Readout A ℝ m N j ρ)
    (f : Readout A Direction m N j ρ) (z o) :
    coeff 0 (select k a χ g f z o) = g z o := by
  unfold select
  split
  · exact ‹_ ∧ _›.1
  rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem select_fixed (p : Site) (τ r : Spacing) (k : ℕ) (a χ : ℝ)
    (g : Readout A ℝ m N j ρ) (f : Readout A Direction m N j ρ) :
    Layout.Fixed p τ r (select k a χ g f) g :=
  fun _ _ _ _ => select_zero ..

theorem select_cost (hχ : 0 ≤ χ) (k : ℕ) (a : ℝ) (g : Readout A ℝ m N j ρ)
    (f : Readout A Direction m N j ρ) (z o) :
    testNorm k a (select k a χ g f z o-C (g z o)) ≤ χ := by
  unfold select
  split
  · exact ‹_ ∧ _›.2
  rwa [sub_self,map_zero]

theorem select_leg (p : Site) (τ r : Spacing) (k : ℕ) (a : ℝ)
    (hD : 1 ≤ D) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2)
    (hg : ∀ z o, |g z o| ≤ D) (f : Readout A Direction m N j ρ) :
    Layout.Leg p τ r (select k a χ g f) g D χ k a := by
  have he : χ ≤ χ*(8*D+1) := le_mul_of_one_le_right hχ (by linarith only [hD])
  refine ⟨?_,fun _ _ _ _ => hg _ _,fun _ _ _ _ => (select_cost hχ ..).trans he⟩
  intro x _ c o
  let z := Layout.mark p τ r x c
  have ht := map_add_le_add (testNorm k a) (select k a χ g f z o-C (g z o)) (C (g z o))
  rw [sub_add_cancel] at ht
  have hb : testNorm k a (C (g z o)) ≤ D := by
    rw [testNorm,radius_C,realNorm_eq]
    exact hg _ _
  exact ht.trans ((add_le_add (select_cost hχ ..) hb).trans (by linarith only [hD,hχ']))

theorem select_eq (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hγ : 0 ≤ γ) (hu : γ ≤ 1) (he : a ≤ γ*s) (hB : γ*(6*B) ≤ χ)
    {z : Signal.Mark} (hz : ∀ o, coeff 0 (f z o) = g z o)
    (hf : ∀ o, testNorm k s (f z o) ≤ 6*B) : select k a χ g f z = f z := by
  funext o
  refine ite_eq_left ⟨hz o,?_⟩
  rw [← hz]
  exact (Exchange.Projection.shrink ha hs hγ hu he _ _).trans
    ((mul_le_mul_of_nonneg_left (hf o) hγ).trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end

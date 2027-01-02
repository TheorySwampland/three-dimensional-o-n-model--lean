module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract a constant from the terminal test before applying the row bounds. Multiplication requires one doubling of the input moment, independent of the running time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Jet (Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos discount_one)
open Fold.Potential.Posterior (crop)
open Word.Arm (Sampling)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp)
open Actual.Ancestor.Advance (panel_read weighted weighted_terms read_envelope)
open Backward (signed signed_terms signed_read)
open Reverse (Cost normAt)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N m n k H i s t j r a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y W : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {x : X} {B D E : ℝ}

variable (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hr : 0 < r) (hB : 1 ≤ B)
    (hu : ∀ j ≤ k, Cost (q s i) r a B (F s x j i) ∧ Cost (q s i) r a B (T s x j i))
    {g : Word A n → Direction} {V : Word A H → Direction}
local notation "E₀" => Fold.Potential.Posterior.Envelope (q s i) k (2*r)
local notation "C₀" => ((k:ℝ)+1)*(B*(1+H)^a)

include hr hB hu in
theorem term (hn : n ≤ H) (hS : n ≤ S s) (hD : 0 < D) (hg : E₀ D g) (j : ℕ) (hj : j ≤ k) :
    |coeff j (panel_read hκ hq F s x i hS g)| ≤ C₀*D ∧
    |coeff j (signed_read T s x i hS g)| ≤ C₀*D := by
  have h₀ := zero_le_one.trans hB
  obtain ⟨h₁,h₂⟩ := both hκ hq hr hB hu hS hD (hg.mono le_rfl (by omega) le_rfl) j hj
  have hl : ((k:ℝ)+1)*(B*(1+n)^a*D) ≤ C₀*D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr hn)) a) h₀) (by positivity)) hD.le
  exact ⟨h₁.trans hl,h₂.trans hl⟩

set_option maxHeartbeats 700000 in
include hr hB hu in
theorem bound (hn : n ≤ H) (hH : H ≤ S s)
    (hD : 0 < D) (hE : 1 ≤ E)
    (hg : ∃ v : Direction, E₀ D (fun y => g y - v)) (hv : E₀ E V) :
    |coeff k (defect hκ hq F T s x i hn hH g V)| ≤ factor k * (C₀)^2 * D * E := by
  obtain ⟨v,hg⟩ := hg
  rw [← center hκ hq F T s x i (fun j hj => (hu j hj.le).1.zero)
    (fun j hj => (hu j hj).2.zero) hn hH g V v,defect]
  have h₁ := term hκ hq hr hB hu hn (hn.trans hH) hD hg
  have h₂ := term hκ hq hr hB hu le_rfl hH (zero_lt_one.trans_le hE) hv
  have h₃ := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    (one_le_mul_of_one_le_of_one_le hB
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg H)) (n := a)))
  refine estimate h₃ hD hE (h₁ k le_rfl).2 ?_
    (fun j hj => (h₁ j hj).1) (fun j hj => (h₂ j hj).1)
  have hp := positive (hq s i) hκ
  have hj := (hv.jet hp (by omega)).product ((hg.lifted hn).jet hp (by omega))
  have hh := Fold.Potential.Posterior.from_jet hp hr hj
  rw [mul_assoc ((k:ℝ)+1)]
  exact read_envelope hp hr hB (F := fun j => F s x j i) (fun j hj => (hu j hj.le).1) hH hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end

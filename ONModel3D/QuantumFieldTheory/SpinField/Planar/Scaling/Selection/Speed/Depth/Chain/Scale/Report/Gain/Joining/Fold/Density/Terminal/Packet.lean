module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Measure
import Mathlib.Tactic.Positivity

/-! Bound the translated terminal observable, keeping the cardinality of its center box explicit. -/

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
open Fold.Potential.Posterior (Envelope)
variable [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D₀ : Detector A X} {hN : D₀.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    (b : Jet.Series l R β hc hκ hq hh D₀ hN hs u w r₀ Y F)
    (h : Fold.Potential.Column l R β hc hκ hq hh D₀ hN hs ξ Y F W T)
    (hR : ∀ᶠ s in l, 0 < R s)
open Fold.Potential.Cell (value)
open Fold.Potential.Center (corrected)
open Meet.Taylor (table)
open Actual.Ancestor (BoundedJet)


include b h in
theorem translated (k r : ℕ) (hr : 2 ≤ r) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ t ≤ R s,
    ∀ {z d H : ℕ} (hd : z+d ≤ H),
      Fold.Potential.Posterior.Envelope (q s (R s+t)) k r
        ((1+(box z).card)*(C*exp (γ*t)))
        (Spread.packet hd (value hκ hq (corrected hκ hq F W) s x (R s+t) d)) := by
  obtain ⟨_,_,h₀⟩ := Fold.Potential.Cell.bundle b h k r hr
  obtain ⟨C,hC,h₁⟩ := h₀ γ hγ
  refine ⟨max 1 C,le_max_left ..,?_⟩
  filter_upwards [h₁] with s hf x hx t ht z d H hd
  have hg := (hf x hx (R s+t) (by omega) d).1
  rw [discount,Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast] at hg
  have hu := Spread.measure (positive (hq s (R s+t)) hκ) (hh s (R s+t))
    (by omega : 0 < r) hd (hg.mono le_rfl (by omega : r ≤ 2*r) le_rfl)
  exact hu.mono le_rfl le_rfl (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
    (mul_pos hC (Real.exp_pos _)).le (by positivity))

theorem volume_one (z : ℕ) {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) (t : ℕ) :
    (1:ℝ) ≤ (1+(box z).card)*(C*exp (γ*t)) :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (one_le_mul_of_one_le_of_one_le hC
      (Real.one_le_exp (mul_nonneg hγ.le (Nat.cast_nonneg t))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end

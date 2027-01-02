module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Segment
import Mathlib.Tactic.Positivity

/-! Uniform moments of the corrected field and a rapid tail for the fixed square truncation on every larger panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Meet (PositiveScale window)
open Scope (Window)
open Transition (Rate Small)

variable {a : ℕ → ℝ} {u₀ j : ℕ → ℕ}

open Backward (kernel)
open Estimate (Limit)
open Potential.Cell (value)
open Chain.Scale.Report.Gain.Carrier (Decays)
local notation "v₀" => value hκ hq Z₀

include b h in
theorem values (ha : PositiveScale l (Scope.scale j)) (d k r : ℕ) (hr : 2 ≤ r) :
    ∃ C E, Bounded l (Scope.scale j) C ∧ Rapid l (Scope.scale j) E ∧
      ∀ᶠ s in l, 0 < C s ∧ 0 < E s ∧ ∀ x, ‖x‖ ≤ 1 →
      ∀ i ≤ R s, (i:ℝ) ≤ d*window (Scope.scale j) s →
      Potential.Posterior.Envelope (q s (R s+i)) k r (C s) (v₀ s x (R s+i) (j s^2)) ∧
      ∀ {M : ℕ} (hm : j s^2 ≤ M), Potential.Posterior.Envelope (q s (R s+i)) k r (E s)
        (v₀ s x (R s+i) M - crop hm (v₀ s x (R s+i) (j s^2))) := by
  obtain ⟨_,_,h₀⟩ := Potential.Cell.bundle b h k r hr
  obtain ⟨C,hC,h₀⟩ := h₀ 1 one_pos
  obtain ⟨δ,hδ,B,hB,h₁⟩ := Insert.value_tail b h k r hr
  have hd := positive l (Scope.scale j) (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,_,(constant ha hC.le).mul hd,
    ((constant ha hB.le).mul hd).times (Scope.tail ha hδ),?_⟩
  filter_upwards [h₀,h₁] with s h₀ h₁
  refine ⟨by positivity,by positivity,?_⟩
  intro x hx i hi ht
  have he := discount_le (t := R s) ht
  refine ⟨((h₀ x hx (R s+i) (by omega) _).1).mono le_rfl (by omega)
    (mul_le_mul_of_nonneg_left he hC.le),fun {_} hm => ?_⟩
  refine (h₁ x hx (R s+i) (by omega) hm).mono le_rfl (by omega) ?_
  have hw : window (Scope.scale j) s ^ 2 = ((j s^2:ℕ):ℝ) := by
    rw [Scope.exact_window,Nat.cast_pow]
  rw [hw]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hB.le) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end

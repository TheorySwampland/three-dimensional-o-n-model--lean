module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Shift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the moving charge with its two actual vacuum factors. Translation of the measured envelope takes place before centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment crop)
open Reference
open scoped Topology

variable {Ω : Type} [Fintype Ω] {Q : Model Ω} {k : ℕ} {Z : ℝ} {F : Ω → Direction}

theorem centered (hz : 1 ≤ Z) (h : Budget Q k (Z^2))
    (hf : BoundedJet (baseline Q) k 144 (Z/2) F)
    (hf' : BoundedJet (baseline Q) k 2 (Z/2) F) :
    Strong Q k (Z^2) (Relay.center Q F) := by
  have hp := zero_le_one.trans hz
  have hq := h (Kernel.reveal id) 2 (by omega)
  have ho : BoundedJet (baseline Q) k 2 1 1 :=
    Relay.Truncate.uniform _ zero_le_one (fun _ => (test_one ..).le)
  have he := Relay.Truncate.law_cost hp hq ho
  rw [mul_one] at he
  have hv := Relay.Truncate.law_cost hp hq hf'
  have h₁ : BoundedJet (baseline Q) k 144 Z (fun _ => Q.law 1) :=
    Moment.uniform _ _ hp fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le he
  have h₂ : BoundedJet (baseline Q) k 72 (Z*(Z/2)) (fun _ => Q.law F) :=
    Moment.uniform _ _ (by positivity) fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le hv
  exact ((hf.product (r := 72) h₁).minus h₂ (by decide)).mono (le_of_eq (by ring))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S : Finset Site} {W : Model (↥S → A)} {n : ℕ} {c : Site}
    {V : (↥(box n) → A) → Direction} {D : ℝ}

theorem center_of_envelope (hz : 1 ≤ Z) (h : Budget W k (Z^2))
    (hp : ∀ T y, 0 < entries q T y) (hh : Homogeneous q)
    (hm : ∀ x, W.base x = entries q S x)
    (hv : StatisticalMechanics.move c (box n) ⊆ S)
    (he : Potential.Posterior.Envelope q k 144 D V)
    (hd : ((k:ℝ)+1)*D ≤ Z/2) :
    Strong W k (Z^2) (Relay.center W (V ∘ crop hv)) := by
  refine centered hz h ?_ ?_
  · exact (Relay.Truncate.from_envelope hp hh hm hv (by decide) he).mono hd
  exact (Relay.Truncate.from_envelope hp hh hm hv (by decide : 0 < (2:ℕ))
    (he.mono le_rfl (by decide) le_rfl)).mono hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Law
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The uncut inserted charge has a fourth moment paid by a uniform exponent. The exponent is chosen before selecting the order of the exterior moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω : Type} [Fintype Ω] {P : Model Ω} {F : Ω → Direction}
    {B D a : ℝ}

theorem centered_fourth (hB : 0 ≤ B) (hq : P.price (Kernel.reveal id) k 4 ≤ B^4)
    (h : BoundedJet (baseline P) k 8 D F)
    (h' : BoundedJet (baseline P) k 2 D F) :
    BoundedJet (baseline P) k 4 (2*B*D) (Relay.center P F) := by
  have hD := h.nonneg
  have hu := Density.Replacement.unit hB hq
  have hv := Density.Replacement.single hB hq h'
  have h₁ : BoundedJet (baseline P) k 8 B (fun _ => P.law 1) :=
    Moment.uniform _ _ hB fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le hu
  have h₂ : BoundedJet (baseline P) k 4 (B*D) (fun _ => P.law F) :=
    Moment.uniform _ _ (by positivity) fun _ => (abs_of_nonneg (apply_nonneg ..)).trans_le hv
  exact ((h.product (r := 4) h₁).minus h₂ (by decide)).mono (le_of_eq (by ring))

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {Q : Model (↥S → A)} {V : (↥(box (j^2)) → A) → Direction}

theorem fourth (hq : Q.price (Kernel.reveal id) k 4 ≤ exp (a*j)^4)
    (hp : ∀ T y, 0 < entries q T y) (hh : Homogeneous q)
    (hm : ∀ x, Q.base x = entries q S x)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (he : Potential.Posterior.Envelope q k 144 (exp (1/2*j)) V)
    (hk : 2*(k+1:ℝ) ≤ exp (1*(j:ℝ))) :
    BoundedJet (baseline Q) k 4 (exp ((a+2)*j)) (Relay.center Q (V ∘ crop hv)) := by
  have hu := Relay.Truncate.from_envelope hp hh hm hv (by decide : 0 < (8:ℕ))
    (he.mono le_rfl (by decide) le_rfl)
  have ht := Relay.Truncate.from_envelope hp hh hm hv (by decide : 0 < (2:ℕ))
    (he.mono le_rfl (by decide) le_rfl)
  refine (centered_fourth (Real.exp_pos _).le hq hu ht).mono ?_
  rw [show 2*exp (a*j)*((k+1:ℝ)*exp (1/2*j)) =
    2*(k+1:ℝ)*(exp (a*j)*exp (1/2*j)) by ring]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end

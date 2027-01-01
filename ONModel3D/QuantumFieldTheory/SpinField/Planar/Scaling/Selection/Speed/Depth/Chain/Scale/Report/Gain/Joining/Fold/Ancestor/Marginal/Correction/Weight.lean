module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional
import Mathlib.Tactic.Positivity

/-! Bound the true extensive density and every normalized inverse projection directly from the layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

open Reference
open Update (Layers)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Taylor (table)
open WordJet.Refine (project)

theorem project_inverse [Fintype Ω] {p : Law Ω} {F : Ω → Direction}
    (d : Ω → I) (hr : 0 < r) (hf : ∀ x, constantCoeff (F x) = 1)
    (h : BoundedJet p k ((k+1)*r) M F) :
    BoundedJet p k r (reciprocal k M) (fun x => (project univ p.mass d F x)⁻¹) :=
  inverse hr (project_one p.positive hf d) (h.project_bound d)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)
    {δ : ℝ} {H : ℕ → Layers A}

def base (N k : ℕ) (D : ℝ) := (k+1:ℝ)*(8*D*(1+(N:ℝ))^3)

theorem potential_bound (hh : Homogeneous q) (N : ℕ) (hr : 0 < r)
    (hd : 0 < δ) (hD : 0 < D) (hH : ∀ i < k, Decays q (max 2 r) δ D (H i)) :
    BoundedJet (table q hq (box N)) k r (base N k D) (energySeries H N) := by
  refine stack hr (by positivity) ?_
  intro i hi
  cases i with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,energy_zero]
    exact Moment.uniform _ _ (by positivity) (fun _ => by rw [abs_zero];positivity)
  | succ i =>
    simp only [energy_succ]
    have h₂ := Update.Ring.energy_price hq hh (le_max_left 2 r) hd hD (hH _ hi) N
    exact (Update.Ring.moment_iff hq hr _).mpr ((Reverse.normAt_mono _ (le_max_right 2 r) _).trans
      ((Update.Ring.moment_iff hq (by omega : 0 < max 2 r) _).mp h₂))

theorem weight_bound (hh : Homogeneous q) (N : ℕ) (hr : 0 < r)
    (hd : 0 < δ) (hD : 0 < D)
    (hH : ∀ i < k, Decays q (max 2 ((k+1)*r)) δ D (H i)) :
    BoundedJet (table q hq (box N)) k r (cost k (base N k D)) (Marginal.weight H N) :=
  tilt hr (energy_zero H N) (potential_bound hq hh N (by positivity) hd hD hH)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end

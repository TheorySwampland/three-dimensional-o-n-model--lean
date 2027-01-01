module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Order
import Mathlib.Tactic.Positivity

/-! A logarithmic residual yields a relative density residual. The small factor occurs to first power, independently of the moment and jet degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

variable [Fintype Ω] {p : Law Ω} {F : Ω → Direction}

def loss (k : ℕ) (E : ℝ) := (k:ℝ) * ((1+E)^(k+1)*(2*E))

theorem relative (hr : 0 < r) (hM : 0 < M) (hf : ∀ x, constantCoeff (F x) = 0)
    (h : BoundedJet p k ((k+1)*(2*r)) M F) :
    BoundedJet p k r (loss k M) (fun x => 1 - Shield.tilt (F x)) := by
  have he : Moment p (2*r) (2*M) (fun x => testNorm k 1 (F x)) :=
    Moment.lower h hM (by positivity) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hu := Update.Fibre.product (plus_power (by positivity : 0 < 2*r) h) he
  refine (hu.mul (g := fun _ => (k:ℝ)) (Nat.cast_nonneg _) (fun _ =>
    (abs_of_nonneg (Nat.cast_nonneg _)).le)).dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact (small (hf x) k).trans (le_abs_self _)

variable [Fintype A] {q : Law (Word A N)} {d : Word A N → I}
    {V W : Word A N → Direction}

def reserve (k r : ℕ) := (k+1)*(2*(2*r))

def extra (k : ℕ) (B E : ℝ) := B * loss k ((k+1:ℝ)*(2*(E+E)))

theorem expense (hd : Reveals d) (hr : 0 < r) (hM : 0 < M)
    (hv : ∀ x, constantCoeff (V x) = 0) (hw : ∀ x, constantCoeff (W x) = 1)
    (hV : BoundedJet q k (2*r) B (fun x => Shield.tilt (V x)))
    (h : ∀ i ≤ k, Discard q (reserve k r) M
      (fun x => coeff i (V x - logOf (W x)))) :
    let F := fun x => V x - logOf (W x)
    BoundedJet q k r (extra k B M)
      (fun x => Shield.tilt (V x) - W x * factor q d F x) := by
  intro f
  have hg := stack (F := gap q d f) (k := k)
    (by unfold reserve;positivity : 0 < reserve k r) (by positivity : 0 ≤ 2*(M+M))
    (fun i hi => gap_moment hd (by unfold reserve;positivity) (h i hi))
  have hx := relative (by positivity : 0 < 2*r) (by positivity)
    (gap_zero q d (discrepancy hv hw)) hg
  have he : (fun x => Shield.tilt (V x) - W x * factor q d f x) =
      fun x => Shield.tilt (V x) * (1 - Shield.tilt (gap q d f x)) :=
    funext fun x => separate q d hv hw x
  rw [he]
  exact hV.product hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end

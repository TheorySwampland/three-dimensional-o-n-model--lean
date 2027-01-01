module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Linked


/-! Use the conditional mean of the formal log discrepancy, so one exterior factor suffices for all orders and all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

def Reveals (d : Word A N → I) : Prop :=
  ∀ x y, d x = d y → ∀ i : ↥(box N), i.val ∉ box (N/4) → x i = y i

variable [Fintype A] {p : Law (Word A N)} {d : Word A N → I}
    {f : Word A N → ℝ}

theorem remove (hd : Reveals d) (hk : 0 < k) (h : Discard p k M f) :
    Moment p k (2*(M+M)) (fun x => E₀ p d f x - f x) := by
  obtain ⟨g,hg,he⟩ := h
  have hs : Sees d g := fun x y h => hg x y (hd x y h)
  refine ((he.post hk d).sub he hk).dom fun x => ?_
  rw [expect_sub,expect_known p hs]
  exact le_of_eq (congrArg abs (sub_sub_sub_cancel_right ..).symm)

variable [Fintype Ω]

def average (p : Law Ω) (d : Ω → I) (F : Ω → Direction) (x : Ω) : Direction :=
  PowerSeries.mk fun n => E₀ p d (fun y => coeff n (F y)) x

theorem coefficient (p : Law Ω) (d : Ω → I) (F : Ω → Direction) (x : Ω) (n : ℕ) :
    coeff n (average p d F x) = E₀ p d (fun y => coeff n (F y)) x := by
  rw [average,coeff_mk]

theorem zero (p : Law Ω) (d : Ω → I) {F : Ω → Direction}
    (h : ∀ x, constantCoeff (F x) = 0) (x : Ω) :
    constantCoeff (average p d F x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coefficient]
  simp only [coeff_zero_eq_constantCoeff_apply,h]
  exact expect_const ..

def factor (p : Law Ω) (d : Ω → I) (F : Ω → Direction) (x : Ω) :=
  Shield.tilt (average p d F x)

theorem same (p : Law Ω) (d : Ω → I) (F : Ω → Direction) {x y : Ω}
    (h : d x = d y) : factor p d F x = factor p d F y := by
  refine congrArg Shield.tilt ?_
  ext n
  rw [coefficient,coefficient]
  exact sees_expect p d _ h

theorem unit (p : Law Ω) (d : Ω → I) {F : Ω → Direction}
    (h : ∀ x, constantCoeff (F x) = 0) (x : Ω) :
    constantCoeff (factor p d F x) = 1 :=
  Shield.tilt_unit (zero p d h x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end

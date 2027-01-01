module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Mean
import Mathlib.Tactic.Abel

/-! After exterior renormalization the error factors exactly into the new weight and a positive-order series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

open Finset PowerSeries WordJet UniqueCFT.Report
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open scoped Classical
local notation "E₀" => Chain.Scale.Report.Gain.Carrier.Balance.expect

variable {A I Ω : Type} {N k r n : ℕ} {M D B : ℝ}

variable [Fintype Ω]

def gap (p : Law Ω) (d : Ω → I) (F : Ω → Direction) (x : Ω) : Direction :=
  average p d F x - F x

theorem gap_zero (p : Law Ω) (d : Ω → I) {F : Ω → Direction}
    (h : ∀ x, constantCoeff (F x) = 0) (x : Ω) :
    constantCoeff (gap p d F x) = 0 := by
  rw [gap,map_sub,zero p d h,h,sub_zero]

omit [Fintype Ω] in
theorem discrepancy {V W : Ω → Direction}
    (hv : ∀ x, constantCoeff (V x) = 0) (hw : ∀ x, constantCoeff (W x) = 1)
    (x : Ω) : constantCoeff (V x - logOf (W x)) = 0 := by
  rw [map_sub,hv,constantCoeff_logOf (hw x),sub_zero]

theorem separate (p : Law Ω) (d : Ω → I) {V W : Ω → Direction}
    (hv : ∀ x, constantCoeff (V x) = 0) (hw : ∀ x, constantCoeff (W x) = 1)
    (x : Ω) :
    let f := fun x => V x - logOf (W x)
    Shield.tilt (V x) - W x * factor p d f x =
      Shield.tilt (V x) * (1 - Shield.tilt (gap p d f x)) := by
  intro f
  have hf : ∀ x, constantCoeff (f x) = 0 := discrepancy hv hw
  have he : V x + gap p d f x = logOf (W x) + average p d f x := by
    unfold gap f
    abel
  rw [mul_sub,mul_one,← Shield.tilt_add (hv x) (gap_zero p d hf x),he,
    Shield.tilt_add (constantCoeff_logOf (hw x)) (zero p d hf x),Grade.tilt_log (hw x)]
  rfl

variable [Fintype A]

theorem gap_moment {p : Law (Word A N)} {d : Word A N → I} {F : Word A N → Direction}
    (hd : Reveals d) (hr : 0 < r)
    (h : Discard p r M (fun x => coeff n (F x))) :
    Moment p r (2*(M+M)) (fun x => coeff n (gap p d F x)) := by
  simp only [gap,map_sub,coefficient]
  exact remove hd hr h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end

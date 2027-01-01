module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Decomposition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Fibre

/-! Compute each coefficient of a projected jet with the ordinary finite posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω I J Z : Type} [Fintype Ω] {p : Law Ω}
    {a : Ω → I} {b : Ω → J} {c : Ω → Z}
    {V W K F T : Ω → Direction} {k r : ℕ} {A B D H R S E L : ℝ}

open Chain.Scale.Report.Gain.Carrier.Balance (expect expect_eq Moment)

theorem coefficient (p : Law Ω) (a : Ω → I) (F : Ω → Direction) (x : Ω) (k : ℕ) :
    coeff k (project univ p.mass a F x) = expect p a (fun y => coeff k (F y)) x := by
  simp only [project,WordJet.Refine.mean,coeff_C_mul,map_sum,expect_eq,div_eq_inv_mul]
  rfl

theorem price_at (hf : BoundedJet p k r A F) {i : ℕ} (hi : i ≤ k) :
    Moment p r A (fun y => coeff i (F y)) := by
  exact (show Moment p r A (fun y => testNorm k 1 (F y)) from hf).dom fun y => by
    refine le_trans ?_ (le_abs_self _)
    simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hi (F y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end

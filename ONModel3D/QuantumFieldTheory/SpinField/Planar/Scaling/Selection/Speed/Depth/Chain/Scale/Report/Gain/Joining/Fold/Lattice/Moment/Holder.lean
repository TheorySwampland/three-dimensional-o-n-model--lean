module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Moment.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Holder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Holder
import Mathlib.Tactic.Positivity

/-! Use a real conjugate exponent to test the density difference against every moment above one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Moment

open Finset Real
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {f g : Ω → ℝ}
    {u r D H δ : ℝ} {m : ℕ}

theorem estimate (hru : r.HolderConjugate u) (hm : 2*u ≤ m)
    (hf : p.mean (fun y => |f y|^m) ≤ H) (hg : p.mean (fun y => |g y|^m) ≤ H)
    (h₁ : p.mean (fun y => |f y-g y|) ≤ D)
    (hδ : 0 < δ) (hb : D*(1+2^m*(H+H)) ≤ (δ^u)^2) (F : Ω → ℝ) :
    |p.mean (fun y => F y * (f y-g y))| ≤ δ * (p.mean (fun y => |F y|^r))^(1/r) := by
  have hD := (p.mean_nonneg (fun y => abs_nonneg (f y-g y))).trans h₁
  have hv := square p hru.symm.lt.le hm f g
  have hs := hv.trans ((mul_le_mul h₁
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)) _)
    (add_nonneg zero_le_one (mul_nonneg (by positivity)
      (add_nonneg (p.mean_nonneg (fun y => pow_nonneg (abs_nonneg (f y)) m))
        (p.mean_nonneg (fun y => pow_nonneg (abs_nonneg (g y)) m))))) hD).trans hb)
  have he := le_of_sq_le_sq hs (Real.rpow_nonneg hδ.le _)
  have hu := Real.rpow_le_rpow
    (p.mean_nonneg (fun y => Real.rpow_nonneg (abs_nonneg (f y-g y)) u)) he
    (one_div_nonneg.mpr hru.symm.pos.le)
  rw [one_div u, Real.rpow_rpow_inv hδ.le hru.symm.ne_zero] at hu
  refine (Chain.Scale.Report.Gain.Interior.mean_holder p hru F (fun y => f y-g y)).trans ?_
  rw [mul_comm δ,one_div u]
  exact mul_le_mul_of_nonneg_left hu
    (Real.rpow_nonneg (p.mean_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Moment
end

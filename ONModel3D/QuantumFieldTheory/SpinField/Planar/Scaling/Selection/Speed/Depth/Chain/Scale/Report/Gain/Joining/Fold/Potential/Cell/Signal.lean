module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! One interpolation treats all lower test coefficients in the real kernel at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open UniqueCFT.Report (Law)
open Meet.Taylor (partition response series partition_unit series_coeff)
open scoped Classical

variable {n i j : ℕ} {x y : Pair}
    {Ω : Type} [Fintype Ω] (p : Law Ω)

set_option maxHeartbeats 700000


open Update.Power (extract)

def probe (n : ℕ) (g : Ω → Direction) (t : ℝ) : Ω → ℝ :=
  ∑ j ∈ range n, t^j • (fun x => coeff j (g x))

def linearResponse (L : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] Direction where
  toFun := response p L
  map_add' := Meet.Correction.response_add p L
  map_smul' c f := Meet.Correction.response_smul p L f c

theorem distribution (L : ℝ → Ω → ℝ) (g : Ω → Direction) (n i : ℕ) :
    ∑ j ∈ range n, extract ((n+1)^2) n (fun t =>
      t^j * coeff i (response p (L t) (fun x => coeff j (g x)))) =
      extract ((n+1)^2) n (fun t => coeff i (response p (L t) (probe n g t))) := by
  simp only [extract,show ∀ t f, response p (L t) f = linearResponse p (L t) f from fun _ _ => rfl,
    probe,map_sum,map_smul,smul_eq_mul,mul_sum]
  rw [sum_comm]

theorem variable_test {H : Ω → Direction} (h : ∀ x, constantCoeff (H x) = 0)
    (g : Ω → Direction) (n : ℕ) :
    coeff n (quotient p H g) = p.mean (fun x => coeff n (g x)) +
      ∑ d ∈ range n, extract ((n+1)^2) n (fun t =>
        coeff (d+1) (response p (path n H t) (probe n g t))) := by
  rw [convolution,sum_range_succ,Nat.sub_self,first_term p h,add_comm]
  refine congrArg (_ + ·) ?_
  calc
    _ = ∑ j ∈ range n, ∑ d ∈ range n, extract ((n+1)^2) n (fun t =>
          t^j * coeff (d+1) (response p (path n H t) (fun x => coeff j (g x)))) :=
        sum_congr rfl fun j hj => (response_link p h (fun x => coeff j (g x)) n).shift
          (mem_range.mp hj)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => distribution p _ g n (d+1)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.End
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.First

/-! The filtered limits for ratios and products take the second
radius to zero first. A fixed positive dilation acts on the same
family of ends by multiplication. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {P Q : Pair}

theorem ratio_limit (h : Quad.Data ν S z μ Δ α) (A B : End) (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun x : ℝ × ℝ => Ordered.m ν z α (x.2 / x.1) P Q) (A.F.curry B.F)
      (𝓝 (first ν z α (A.ratio B) P Q)) :=
  (tendsto_map'_iff (g := fun x : ℝ × ℝ => x.2 / x.1)).mp (first_limit h (A.ratio B) hp hq)

theorem times_limit (h : Quad.Data ν S z μ Δ α) (A B : End) (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun x : ℝ × ℝ => Ordered.m ν z α (x.1 * x.2) P Q) (A.F.curry B.F)
      (𝓝 (first ν z α (A.times B) P Q)) :=
  (tendsto_map'_iff (g := fun x : ℝ × ℝ => x.1 * x.2)).mp (first_limit h (A.times B) hp hq)

theorem shift_limit (h : Quad.Data ν S z μ Δ α) (A : End) (r : ℝ) (hr : 0 < r)
    (hp : Safe P) (hq : Safe Q) :
    Tendsto (fun t => Ordered.m ν z α (r*t) P Q) A.F (𝓝 (first ν z α (A.shift r hr) P Q)) :=
  (tendsto_map'_iff (g := fun t : ℝ => r*t)).mp (first_limit h (A.shift r hr) hp hq)

theorem End.shift_one (A : End) : A.shift 1 one_pos = A := by
  cases A
  simp [End.shift]

theorem End.shift_shift (A : End) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (A.shift r hr).shift s hs = A.shift (s*r) (mul_pos hs hr) := by
  simp [End.shift, Function.comp_def, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

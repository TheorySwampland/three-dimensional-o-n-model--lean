module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample

/-!
# The transverse mirror norm and the odd projection
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Mesh.Grid (centered)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)

variable {a : ℝ}

theorem mirror_flip (hν : Row β ν) (hX : IsBoundedObservable X) (s : ℕ) :
    mirror ν (flip X) s = mirror ν X s := by
  have ht : IsBoundedObservable (turn s X) := hX.reindex _
  have he := Detect.integral_flip hν 0 0 (hX.mul ht).1
  have eq : QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 = M :=
    (Odd.Parity.axial_point 0).symm
  rw [eq] at he
  apply congrArg Real.sqrt
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change X (ω ∘ M) * X ((ω ∘ axisReflection 2 (2*s)) ∘ M) =
    X (ω ∘ M) * X ((ω ∘ M) ∘ axisReflection 2 (2*s))
  exact congrArg (_ * ·) (congrArg X (funext fun x => congrArg ω (commute s x)))

theorem mirror_skew (hν : Row β ν) (hX : Local r X) (hr : r ≤ s) :
    mirror ν (skew X) s ≤ 2 * mirror ν X s := by
  have hu := sub_le hν (local_box (hX.mono hr) ν) (local_box (local_flip (hX.mono hr)) ν)
  rw [mirror_flip hν hX.bounded, ← two_mul] at hu
  exact hu

theorem skew_change (hν : Row β ν) (hX : Local r X)
    {l : ℕ} (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) {u : Site} (hu : u ∈ box l) :
    mirror ν (skew (shift u X - X)) s ≤
      2 * ((3 * rate * l / s) * mirror ν (centered ν X) (s/2)) := by
  have h₁ := local_sub (hX.translate hu) (hX.mono (Nat.le_add_right r l))
  refine (mirror_skew hν h₁ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [shift_sub_center ν]
  exact change_le hν (local_box (local_center hX ν) ν) hr hl hs hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end

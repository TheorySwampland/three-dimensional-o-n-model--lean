module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid

/-! The sparse average of one odd test in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

theorem Test.sparse (hX : Test r X P) (hν : Row β ν) (d : ℕ) :
    Test (width d * r) (sparse d r X) P := by
  have ha := average_support hν (hX.local ν) (S := box d) (f := cell r)
    (l := reach d r) fun _ hu => cell_inside r hu
  have hb := bounded_sum (S := box d) (F := fun u => shift (cell r u) X)
    fun _ _ => hX.bounded.translate _
  refine ⟨hb.smul _, (ha.enlarge (radius_bound d r)).dependsOn, ?_, sparse_odd hX d⟩
  intro O hO σ τ hστ
  simp only [sparse_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_)
  exact hX.invariant O hO (moveSpin (cell r u) σ) (moveSpin (cell r u) τ)
    fun x => hστ (cell r u + x)

theorem sparse_error (hν : Row β ν) (hX : Test r X P)
    {d : ℕ} (hr : 0 < r) (hs : 8 * (width d * r) ≤ s) :
    mirror ν (X - sparse d r X) s ≤
      (3 * rate * (reach d r) / s) * mirror ν X (s/2) := by
  have := radius_bound d r
  exact average_error hν (hX.local _) (by omega) (by omega) (by omega)
    ⟨0, origin_mem _⟩ fun _ hu => cell_inside r hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end

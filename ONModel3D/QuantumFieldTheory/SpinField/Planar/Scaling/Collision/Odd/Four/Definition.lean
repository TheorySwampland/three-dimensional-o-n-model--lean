module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound

/-! The old pair of positive legs and the two negative insertions
give one coefficient, independent of any exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (factor)

def four (ν : State) (z : UnitFn) (n : ℕ) (Δ u : ℝ) (p q v w : Site) :=
  Cloud.site ν z n [p,q] [v,w] / factor Δ u / powerKernel Δ 0 (point n w)

theorem four_nonneg {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (n : ℕ) (Δ : ℝ) {u : ℝ} (hu : 0 < u) (p q v w : Site) :
    0 ≤ four ν z n Δ u p q v w :=
  div_nonneg (div_nonneg (Cloud.site_nonneg hν z n _ _) (Ring.factor_pos Δ hu).le)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem four_comm (ν : State) (z : UnitFn) (n : ℕ) (Δ u : ℝ) (p q v w : Site) :
    four ν z n Δ u p q v w = four ν z n Δ u q p v w := by
  rw [four,four,Cloud.site_perm ν z n (List.Perm.swap q p []) (List.Perm.refl [v,w])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end

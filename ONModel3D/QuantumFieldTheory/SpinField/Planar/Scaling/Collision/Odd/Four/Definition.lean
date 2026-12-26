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

def fourAt (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (u : ℝ) (p q v w : Site) :=
  Cloud.site ν z n [p,q] [v,w] / Γ.rate u / Γ.kernel 0 (point n w)

private theorem four_nonneg_of_kernel {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) {u : ℝ} (hu : 0 < u) (p q v w : Site)
    (hk : 0 ≤ Γ.kernel 0 (point n w)) : 0 ≤ fourAt ν z n Γ u p q v w :=
  div_nonneg (div_nonneg (Cloud.site_nonneg hν z n _ _) (Γ.pos hu).le) hk

theorem four_nonneg_at {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (n : ℕ) (Γ : Ring.Gauge) {u r : ℝ} (hu : 0 < u) (p q v w : Site)
    (hw : Between n r w) : 0 ≤ fourAt ν z n Γ u p q v w := by
  have hp : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  exact four_nonneg_of_kernel hν z n Γ hu p q v w
    (Ring.Control.kernel_pos Γ (norm_pos_iff.mp hp).symm).le

theorem four_comm_at (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (u : ℝ)
    (p q v w : Site) : fourAt ν z n Γ u p q v w = fourAt ν z n Γ u q p v w := by
  rw [fourAt,fourAt,Cloud.site_perm ν z n (List.Perm.swap q p []) (List.Perm.refl [v,w])]

theorem four_nonneg {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (n : ℕ) (Δ : ℝ) {u : ℝ} (hu : 0 < u) (p q v w : Site) :
    0 ≤ four ν z n Δ u p q v w :=
  four_nonneg_of_kernel hν z n (Ring.homogeneous Δ) hu p q v w
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem four_comm (ν : State) (z : UnitFn) (n : ℕ) (Δ u : ℝ) (p q v w : Site) :
    four ν z n Δ u p q v w = four ν z n Δ u q p v w :=
  four_comm_at ν z n (Ring.homogeneous Δ) u p q v w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end

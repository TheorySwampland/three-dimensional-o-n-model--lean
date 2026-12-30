module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Price
import Mathlib.Tactic.Linarith

/-! Data on a finite visit. The estimates for all rates are simultaneous
and the comparison multiplier at each wall is selected before the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

structure Data (p : Control) (ν : Grid.Law) (R M : ℝ) (V : Fin 3 → Observable) (a : ℝ → ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  positive : 0 < R
  nonneg : 0 ≤ M
  room : p.span ≤ p.c*M
  large : ∀ x ∈ Icc (-M) M, 4 ≤ shell R x
  scale : ∀ x ∈ Icc (-M) M, ∃ B ∈ Icc 4 p.C, Scaled ν (shell R x) B p.δ p.C
  transfer : ∀ x ∈ Icc (-M) M, ∀ X, Reading ν (shell R x) X → ∀ y ≥ x,
    prediction X ⌊shell R y⌋₊ ≤ p.C * prediction X ⌊shell R x⌋₊
  amplitude : ∀ r ∈ Ioc 0 p.c, a r ∈ Icc (exp (-M)) p.C
  localize : ∀ x ∈ Icc (-M) M, ∀ i, Reading ν (shell R x / 2) (V i)
  polar : Polar V
  curl : ∀ x ∈ Icc (-M) M, Curled (shell R x) V (exp (-2*M))
  initial : ∀ x ∈ Icc (-M) M, ∀ r ∈ Ioc 0 p.c, m (shell R x) V ≤ budget 4 x r (a r)

def Paid (p : Control) (R : ℝ) (a : ℝ → ℝ) (x : ℝ) (A : Observable) : Prop :=
  ∀ r ∈ Ioc 0 p.c, prediction A ⌊shell R x⌋₊ ≤ p.scalar * budget 3 x r (a r)

variable {p : Control} {ν : Grid.Law} {R M x y r : ℝ} {V : Fin 3 → Observable} {a : ℝ → ℝ}
    {A : Observable}

theorem Form.read (h : Form ν R x A) (hR : 0 < R) : Reading ν (shell R x) A :=
  h.localize.mono (by linarith only [shell_pos hR x])

namespace Data

theorem size_pos (h : Data p ν R M V a) (hr : r ∈ Ioc 0 p.c) : 0 < a r :=
  (exp_pos _).trans_le (h.amplitude r hr).1

theorem defect_transfer (h : Data p ν R M V a) (hx : x ∈ Icc (-M) M) (hf : Form ν R x A)
    (hy : x ≤ y) :
    m (shell R y) (defect R V A) ≤ p.C * m (shell R x) (defect R V A) := by
  have h₁ := hf.defect_reading h.free (h.large _ hx) (h.localize _ hx)
  rw [m,m,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    h.transfer x hx _ ((h₁ i).mono (by linarith only [h.large x hx])) y hy

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end

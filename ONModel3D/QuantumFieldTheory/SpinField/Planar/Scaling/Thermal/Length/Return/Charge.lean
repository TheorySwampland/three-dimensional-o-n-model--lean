module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Shift

/-! A common shift of the fixed and smeared legs on an active row
preserves its harmonic readings. The same row supplies all units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open NonGaussian Harmonic Bridge.Chain.Lattice QFTInfra.Foundation
open Harmonic.Spatial (point)
open Collision (State)

variable {κ l : Type} [Fintype κ] [Fintype l] {ν : State}

theorem value_nonneg (hν : Active ν) (q : κ → Label) (x : κ → Site) :
    0 ≤ Harmonic.value ν q x :=
  hν.corr_nonneg _

theorem kernel_shift (hν : Active ν) (R : ℕ) (q : κ → Label) (x : κ → Site) (e : Site) :
    kernel ν R q (fun i => e + x i) = kernel ν R q x := by
  rw [kernel, kernel, hν.value_shift]

/-- A common shift of the windows and of the fixed sites. -/
theorem smear_shift (hν : Active ν) (n : ℕ) (p : κ → Point 2 → ℝ)
    (q : κ ⊕ l → Label) (z : l → Site) (e : Site) :
    smear ν n (fun k Y => p k (Y-point n e)) q (fun i => e+z i) = smear ν n p q z := by
  rw [smear,smear,← (Equiv.addLeft fun _ : κ => e).tsum_eq]
  congr 1
  refine tsum_congr fun x => ?_
  have hx : Sum.elim ((Equiv.addLeft fun _ : κ => e) x) (fun i => e+z i) = fun j => e+Sum.elim x z j := by
    funext j
    cases j <;> rfl
  rw [integrand, integrand, hx, hν.kernel_shift]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Harmonic.Spatial.point_sub]
  exact congrArg (p k ∘ point n) (add_sub_cancel_left e (x k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

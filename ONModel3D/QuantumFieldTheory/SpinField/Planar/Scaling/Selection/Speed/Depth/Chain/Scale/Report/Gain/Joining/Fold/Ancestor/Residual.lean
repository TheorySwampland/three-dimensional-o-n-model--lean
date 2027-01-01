module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Difference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same exterior residual for every bounded test, including the mean of a block test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}


variable {Z : Type} {e : Ω → Y} {c : Ω → Z} {W V L : Ω → Direction}
    {E M N P : ℝ}

theorem unit_bound (p : Law Ω) (k r : ℕ) {u : Ω → ℝ}
    (hu : ∀ x, |u x| ≤ 1) : BoundedJet p k r 1 (fun x => C (u x)) := by
  apply Moment.uniform _ _ zero_le_one
  intro x
  rw [abs_of_nonneg (apply_nonneg ..),testNorm,radius_eq,sum_range_succ']
  simpa only [coeff_C,Nat.succ_ne_zero,↓reduceIte,realNorm_eq,abs_zero,zero_mul,
    sum_const_zero,zero_add,pow_zero,mul_one] using hu x

structure Residual (p : Law Ω) (e : Ω → Y) (c : Ω → Z) (W V L : Ω → Direction)
    (k r : ℕ) (E M N P : ℝ) : Prop where
  defect : BoundedJet p k (2*(2*r)) E (fun x => V x - project univ p.mass e W x * L x)
  weight : BoundedJet p k (2*(2*(2*(2*r)))) M W
  inverse : BoundedJet p k (2*(2*(2*r))) N (fun x => (project univ p.mass e W x)⁻¹)
  distant : BoundedJet p k (2*(2*(2*r))) N (fun x => (project univ p.mass c W x)⁻¹)
  output : BoundedJet p k (2*r) P (fun x => (project univ p.mass c V x)⁻¹)

def payment (E M N P A : ℝ) := E*(M*A*N + M*A*N)*P

theorem Residual.charge (h : Residual p e c W V L k r E M N P)
    (hr : 0 < r) (hg : BoundedJet p k (2*(2*(2*(2*r)))) A g) :
    BoundedJet p k r (payment E M N P A) (error p.mass e c W V L g) :=
  change_gross hr h.defect h.weight h.inverse h.distant h.output hg

theorem Residual.test (h : Residual p e c W V L k r E M N P)
    (hr : 0 < r) {u : Ω → ℝ} (hu : ∀ x, |u x| ≤ 1) :
    BoundedJet p k r (payment E M N P 1) (error p.mass e c W V L fun x => C (u x)) :=
  h.charge hr (unit_bound p k _ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

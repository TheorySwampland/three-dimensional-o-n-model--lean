module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No factor in the iterated null derivative of the two-point power vanishes for an exponent strictly between zero and two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

def falling (s : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (s-2*i)

theorem falling_ne {s : ℝ} (hs : 0 < s) (ht : s < 2) (k : ℕ) : falling s k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases i with
  | zero => simpa using hs.ne'
  | succ i =>
    have h : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    push_cast
    exact ne_of_lt (by linarith only [ht,h])

variable {p : Point 2}

theorem radial_jet (s : ℝ) (k : ℕ) (hp : p ≠ 0) :
    jet (axis 0) (axis 1) k (radial s) p =
      (falling s k:ℂ) * (coordinate p ^ k * radial (s-2*k) p) := by
  induction k generalizing p with
  | zero => simp [falling,jet_zero]
  | succ k ih =>
    let r := s-2*k
    let f (x : Point 2) := coordinate x ^ k * radial r x
    let g (x : Point 2) := (falling s k:ℂ) * f x
    have he : jet (axis 0) (axis 1) k (radial s) =ᶠ[𝓝 p] g := by
      filter_upwards [eventually_ne_nhds hp] with x hx
      exact ih hx
    have hd := coordinate.differentiableAt (x := p)
    have ht := (radial_smooth hp r).differentiableAt (by simp)
    have hf : DifferentiableAt ℝ f p := (hd.pow k).mul ht
    rw [jet_succ,step,he.fderiv_eq]
    change step _ _ g p = _
    rw [constant_step _ _ _ hf]
    unfold f
    have hpw : DifferentiableAt ℝ (fun z => coordinate z ^ k) p := hd.pow k
    have hfall : falling s (k+1) = falling s k * (s-2*(k:ℝ)) := Finset.prod_range_succ _ k
    rw [product _ _ hpw ht,power _ _ k hd,coordinate_step,radial_step hp,hfall]
    have hr : r-2 = s-2*((k+1:ℕ):ℝ) := by unfold r;push_cast;ring
    rw [hr]
    unfold r
    push_cast
    ring

theorem radial_nonzero {s : ℝ} (hs : 0 < s) (ht : s < 2) (k : ℕ)
    (hp : p ≠ 0) (hc : coordinate p ≠ 0) :
    jet (axis 0) (axis 1) k (radial s) p ≠ 0 := by
  rw [radial_jet s k hp]
  refine mul_ne_zero (by exact_mod_cast falling_ne hs ht k)
    (mul_ne_zero (pow_ne_zero _ hc) ?_)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (radius_pos hp) _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end

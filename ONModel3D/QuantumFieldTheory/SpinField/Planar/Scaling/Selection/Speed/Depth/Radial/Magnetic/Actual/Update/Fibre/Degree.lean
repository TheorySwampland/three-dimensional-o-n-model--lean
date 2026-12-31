module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! Deleting independent rings is linear in deletion flags.
A conditional response at order n therefore reads at most n flags
in each summand. This holds for every observation map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset hiding expect
open PowerSeries UniqueCFT.Report
open Meet.Reading.Orbit.Insertion (Degree)
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {X I J : Type} [Fintype X] (p : Law X) (u : X → I)
    {E : Finset J → X → ℝ} (h : Degree 1 E)

include h in
omit [Fintype X] in
theorem power_degree (n : ℕ) : Degree n (fun S => (E S)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Degree.const _ _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.combine h (· * ·) add_mul mul_add

include h in
theorem raw_degree (f : X → ℝ) (n : ℕ) :
    Degree n (fun S x => coeff n (raw p u (E S) f x)) := by
  simp only [raw_coeff]
  refine (power_degree h n).map
    (fun g x => (n.factorial:ℝ)⁻¹ * expect p u (fun y => f y * g y) x) ?_
  intro a b
  funext x
  simp only [Pi.add_apply,mul_add,expect_add]

include h in
theorem response_degree (f : X → ℝ) (n : ℕ) :
    Degree n (fun S => response p u n (E S) f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let G (i : ℕ) (S : Finset J) (x : X) :=
      response p u i (E S) f x * coeff (n-i) (raw p u (E S) 1 x)
    have hg : Degree n (fun S => ∑ i ∈ range n, G i S) := by
      refine Degree.sum (range n) G ?_
      intro i hi
      have hi' := mem_range.mp hi
      have he := (ih i hi').combine (raw_degree p u h 1 (n-i)) (· * ·) add_mul mul_add
      rw [Nat.add_sub_of_le hi'.le] at he
      exact he
    refine Eq.mp (congrArg (Degree n) ?_) ((raw_degree p u h f n).sub hg)
    funext S x
    simp only [Pi.sub_apply,Finset.sum_apply]
    exact (Meet.Taylor.recursion (slice p u x) (fun y => E S y.val) (fun y => f y.val) n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Polynomial
import Mathlib.Tactic.Ring

/-! Against an alternating source, either order of the replica
product gives the same symmetrized quadratic coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial (Good)
open Stress.Insertion.Radial.Buffer (mass)
open Dose.Neutral.Dipole (vacuum)
open Dose.Neutral.Fourier (cosine)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region)
open Angular.Double (wedge)
open scoped Topology InnerProductSpace

variable {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {n : ℕ} {a : Sheet}
    {R : Region a} {κ : Location → ℝ}

open Angular.Response (point blended alternate entry)
open Angular.Double (simple)
variable {m : ℕ}

def weight (Δ : ℝ) (z : Config 2 n) := ∏ j, mass Δ (z j)

theorem blend (K : Critical.Interaction.Kernel 2) (Δ : ℝ)
    (p : Fin n → Bool) (q : Fin m → Bool) (u : Config 2 n) (z : Config 2 m) :
    blended K Δ p q (Fin.append u z) =
      (weight Δ u * weight Δ z) • Initial.join K Δ p q u z := by
  have he : Fin.append p (fun j => !(q j)) =
      fun i => !(Fin.append (fun i => !(p i)) q i) := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [Fin.append_left,Bool.not_not]
    | right j => simp only [Fin.append_right]
  have hw : weight Δ (Fin.append u z) = weight Δ u * weight Δ z := by
    simp only [weight,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  rw [blended,point,point,he,Lattice.cosine_negate,← smul_add,smul_comm,Initial.join]
  exact congrArg (· • _) hw

private theorem skew {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d e f : H) (r t : ℝ) :
    ⟪wedge a b,(Real.sqrt 2)⁻¹ •
      (simple (r • c) ((r*t) • d) - simple ((r*t) • f) (r • e))⟫_ℝ =
    (r^2*t) * ⟪wedge a b,(1/2 : ℝ) • (wedge c d + wedge e f)⟫_ℝ := by
  rw [real_inner_smul_right,real_inner_smul_right,inner_add_right,Double.wedge_inner,
    Double.wedge_inner,wedge,real_inner_smul_left,← mul_assoc,← sq,inv_pow,
    Real.sq_sqrt zero_le_two,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [Double.simple_inner,real_inner_smul_right]
  ring

theorem linear_entry (x : Dose.Leg.Magnetic K Δ)
    (q : Fin n → Bool) (z : Config 2 n) (p : Location) :
    entry x ![true,false] ![true,false] q (two p) z =
      ((weight Δ (two p))^2 * weight Δ z) *
        ⟪wedge (vacuum K Δ) x,linearAt K Δ q z p⟫_ℝ := by
  rw [entry,alternate,blend,point]
  have h := skew (vacuum K Δ) x (cosine K Δ (two p) ![true,false])
    (Initial.join K Δ ![true,false] q (two p) z) (cosine K Δ (two p) ![true,false])
    (Initial.join K Δ ![true,false] q (two p) z) (weight Δ (two p)) (weight Δ z)
  rw [← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at h
  exact h

theorem quadratic_entry (x : Dose.Leg.Magnetic K Δ)
    (q : Fin n → Bool) (z : Config 2 n) (u : Location × Location) (b : Bool) :
    entry x (signs4 b) (signs4 (!b)) q (four u) z =
      ((weight Δ (four u))^2 * weight Δ z) *
        ⟪wedge (vacuum K Δ) x,quadraticAt K Δ q z u⟫_ℝ := by
  rw [entry,alternate,blend,blend,point,point]
  have h := skew (vacuum K Δ) x (cosine K Δ (four u) (signs4 b))
    (Initial.join K Δ (signs4 (!b)) q (four u) z) (cosine K Δ (four u) (signs4 (!b)))
    (Initial.join K Δ (signs4 b) q (four u) z) (weight Δ (four u)) (weight Δ z)
  cases b
  · rw [add_comm] at h
    exact h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end

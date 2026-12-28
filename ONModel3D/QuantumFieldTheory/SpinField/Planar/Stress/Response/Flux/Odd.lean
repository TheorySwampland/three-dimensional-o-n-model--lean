module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Parity

/-! Parity of the quadratic Taylor term in the local sensor basis.
The coefficient acquires one minus sign after the translation labels
of the differentiated table are also reflected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


variable {o : Point 2} {d e f : ℝ} {p q r P Q R : Chain.Probe}
    {J : Chain.Jet} {I : Chain.Flux}

theorem Reflected.two (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hJ : ∀ x, J (mirror o x) = pull o (J x)) (x y : Point 2) :
    Chain.two J (mirror o x) (mirror o y) P Q = -(d * e) * Chain.two J x y p q := by
  rw [Chain.two, Chain.two, hJ x, hJ y, ← map_sub, hp.first hq, hp.first hq]
  ring

theorem Reflected.three (hp : Reflected o d p P) (hq : Reflected o e q Q)
    (hr : Reflected o f r R) (hJ : ∀ x, J (mirror o x) = pull o (J x))
    (hI : ∀ x y z, I (mirror o x) (mirror o y) (mirror o z) = I x y z)
    (x y z : Point 2) :
    Chain.three J I (mirror o x) (mirror o y) (mirror o z) P Q R =
      -(d * e * f) * Chain.three J I x y z p q r := by
  have ha (u v w : Point 2) :
      Chain.delta J (mirror o u) (mirror o v) (mirror o w) = pull o (Chain.delta J u v w) := by
    simp only [Chain.delta, hJ, map_smul, map_add, map_sub]
  have hb : Chain.centroidMotion J (mirror o x) (mirror o y) (mirror o z) =
      pull o (Chain.centroidMotion J x y z) := by
    simp only [Chain.centroidMotion, hJ, map_smul, map_add]
  simp only [Chain.three, hb, ha, hp.second hq hr, hp.volume hq hr, pull_rigidFlux, hI]
  ring

theorem coefficient_mirror (hJ : ∀ x, J (mirror o x) = pull o (J x))
    (hI : ∀ x y z, I (mirror o x) (mirror o y) (mirror o z) = I x y z)
    (n : ℕ) (x : Fin n → Point 2) (b : Fin n → Chain.Label) :
    Chain.coefficient J I n (mirror o ∘ x) b =
      -(∏ i, parity (b i)) * Chain.coefficient J I n x b := by
  by_cases h₂ : n = 2
  · subst n
    rw [Fin.prod_univ_two]
    exact (reflected o (x 0) (b 0)).two (reflected o (x 1) (b 1)) hJ (x 0) (x 1)
  by_cases h₃ : n = 3
  · subst n
    rw [Fin.prod_univ_three]
    exact (reflected o (x 0) (b 0)).three (reflected o (x 1) (b 1))
      (reflected o (x 2) (b 2)) hJ hI (x 0) (x 1) (x 2)
  rw [Chain.coefficient_zero h₂ h₃, Chain.coefficient_zero h₂ h₃, mul_zero]

theorem quadratic_odd {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) (o : Point 2)
    (n : ℕ) (x : Fin n → Point 2) (b : Fin n → Chain.Label) :
    term (quadratic v o) n (mirror o ∘ x) b =
      -(∏ i, parity (b i)) * term (quadratic v o) n x b :=
  coefficient_mirror (rigid_mirror hv o) (triangle_mirror v o) n x b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Orbit.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Smooth

/-! An entire perturbation sequence for a bounded physical trace.
Its half-period vectors converge to the projected exponential of the
angular integral, and its initial perturbations converge strongly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Critical Filter MeasureTheory Perturb
open Recovery.Plane (space vacuum project)
open UniqueCFT.Modular
open scoped Topology

variable {Q : FieldLaw 2}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {j : space Q →ₗᵢ[ℂ] H} {c : ℝ} {X : Field 2 → ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

def sweep (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (x : Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  primitive (rotated ht x) Real.pi

theorem terminal (hX : TraceAction M j c X)
    (he : MemLp (fun w => Real.exp (sweep ht (reading hX) w)) 2 Q.toMeasure) :
    tracePath ht hX Real.pi [] = j (expVector he) := by
  refine realize_eq j he ?_
  filter_upwards [density_ae ht hX Real.pi []] with w hw
  rw [hw,show factor X [] w = 1 from rfl,mul_one]
  rfl

/-- Approximate multiplication by a bounded reading and creation of its
angular exponential with the same entire orbits. -/
theorem bounded_twist (hX : TraceAction M j c X)
    (hΩ : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
    (he : MemLp (fun w => Real.exp (sweep ht (reading hX) w)) 2 Q.toMeasure)
    {B : H →L[ℂ] H} (hB : B ∈ M)
    (hm : ∀ Y Z : Lp ℂ 2 Q.toMeasure, ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ) * Y w) →
      B (j (project Q Y)) = j (project Q Z)) :
    ∃ V A W : ℕ → ℂ → H →L[ℂ] H,
      (∀ n, Twist h h' (fun z => -V n z) (A n) (W n)) ∧
      (∀ n, ‖V n 0‖ ≤ c) ∧
      (∀ x, Tendsto (fun n => V n 0 x) atTop (𝓝 (B x))) ∧
      Tendsto (fun n => A n (Real.pi * Complex.I) Ω) atTop (𝓝 (j (expVector he))) := by
  let C := fun _ : Unit => c
  let Y := fun _ : Unit => X
  have hY : ∀ i, TraceAction M j (C i) (Y i) := fun _ => hX
  obtain ⟨D,V,hD,hV,h₀,h₁⟩ := traceWord_approx hY hΩ ha
  have hB' : D () = B := by
    refine unique_vacuum h' (hD ()).1 hB ?_
    rw [← (traceWord_nil hY).trans hΩ,← (hD ()).2.2.2]
    refine (hm _ _ ?_).symm
    filter_upwards [lift_ae (angleProduct_mem hY ((0,())::[])),lift_ae (angleProduct_mem hY [])]
      with w hw hw'
    rw [hw,hw',angleProduct_cons,tiltField_zero,Complex.ofReal_mul]
  choose A W hT using fun n => negative_twist (hV n ()).1 (hV n ()).2.2
  refine ⟨fun n => V n (),A,W,hT,fun n => (hV n ()).2.1,fun x => ?_,?_⟩
  · rw [← hB']
    exact h₀ () x
  have hnorm : ‖Ω‖ ≤ 1 := by rw [← hΩ,j.norm_map,Recovery.Plane.norm_vacuum]
  have hpath (n : ℕ) := orbit_evolution (V := V n) (c := c) hnorm
    (fun i => (hV n i).1) (fun i => (hV n i).2.1) (hT n)
  rw [← terminal hX he]
  exact Evolution.tendsto hpath (trace_evolution ht hX)
    (fun {_ l} hl => h₁ l hl.order fun p hp => (hl.room p hp).2) Valid.full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

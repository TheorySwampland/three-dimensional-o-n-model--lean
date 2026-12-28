module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Angular

/-! Read the neutral test with the two antipodal preparations on
one and the same radial space. No asymptotic angular expansion or
eigenvalue of the odd channel is an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral (Turns MatrixElement ground)
open Neutral.Angular (step exponent)
open NonGaussian (betaChi)
open Crossing (Spectrum)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {R : Turns C} {s : E} {d : ℝ}
    {F : ℕ → Bool → MatrixElement E}

structure Preparation (K : Kernel 2) (R : Turns C) (i : Fin 3) (s : E) (Δ d : ℝ)
    (F : ℕ → Bool → MatrixElement E) where
  leg : Option E → Magnetic K Δ
  vacuum : leg none = pole K Δ (location (pair i).1)
  real : ∀ x : E, R.move i x = x → leg (some x) ∈ realSpan K Δ
  dipole : ∀ x : E, R.move i x = x → Dipole (pair i).1 (leg (some x)) ⟪x,s⟫_ℝ (d-2*Δ)
  matrix : ∀ v w, R.fixes i v → R.fixes i w → ∀ᶠ n : ℕ in atTop,
    let T := flow (magneticExtension K) Δ (step (n-1))
    F n true v w = Real.exp (-Δ) * ⟪leg v,T (leg w)⟫_ℝ ∧
    F n false v w = Real.exp (-Δ) * ⟪leg v,T (flip K Δ i (leg w))⟫_ℝ

variable (P : Preparation K R i s Δ d F)

theorem Preparation.read (h : Geometry K Δ) (v : Option E) (hv : R.fixes i v) :
    Dipole (pair i).1 (P.leg v) (ground s v) (exponent Δ d v) := by
  cases v with
  | none => rw [P.vacuum]; exact h.vacuum _
  | some x => exact P.dipole x hv

include P in
theorem Preparation.answer (h : Geometry K Δ) (v : Option E) (hv : R.fixes i v) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (n*Δ) * F n true v none =
        Neutral.Angular.response (ground s v) (exponent Δ d v) (step n) ∧
      Real.exp (n*Δ) * F n false v none =
        Neutral.Angular.response (ground s v) (exponent Δ d v) (-step n) := by
  have hx := P.read h v hv
  filter_upwards [P.matrix v none hv trivial,hx.collinear h true,hx.collinear h false,
    eventually_ge_atTop 1] with n he hp hm hn
  have ht : flip K Δ i (pole K Δ (location (pair i).1)) =
      pole K Δ (-location (pair i).1) := h.pole_pair (pair_lt i).ne (.inl rfl) true
  dsimp only at he
  rw [he.1,he.2,← mul_assoc,← mul_assoc,reserve_step n hn,P.vacuum,ht]
  exact ⟨hp,hm⟩

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {μ : Spectrum}

theorem pairing (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν S f u Q)
    (r : Bond.Radial Q Δ μ) (P : Preparation r.K R i s Δ d F) :
    Nonempty (Neutral.Angular.Pairing R i s Δ d F) := by
  classical
  have hg := geometry hν hf hb h r
  let Y (v) := if R.fixes i v then P.leg v else 0
  have hy (v) : Y v ∈ realSpan r.K Δ := by
    by_cases hv : R.fixes i v
    · rw [show Y v = P.leg v from ite_eq_left hv]
      cases v with
      | none => rw [P.vacuum]; exact pole_real (pole_ne _) (pole_inside _)
      | some x => exact P.real x hv
    rw [show Y v = 0 from ite_eq_right hv]
    exact Submodule.zero_mem _
  have hz (v) : Balanced (pair i).2 (Y v) := by
    by_cases hv : R.fixes i v
    · rw [show Y v = P.leg v from ite_eq_left hv]
      exact (P.read hg v hv).balanced hg (pair_lt i).ne
    rw [show Y v = 0 from ite_eq_right hv]
    exact Eventually.of_forall fun _ => by simp
  obtain ⟨A,B,ha⟩ := channels hν hf hb ht h r (R.fixes i) Y hy hz
  refine ⟨⟨A,B,?_,P.answer hg⟩⟩
  intro v w hv hw
  filter_upwards [P.matrix v w hv hw,eventually_ge_atTop 1] with n he hn
  have hm := ha n hn v w
  dsimp only at hm he
  simp only [Y,ite_eq_left hv,ite_eq_left hw] at hm
  rw [he.1,he.2,← mul_assoc,← mul_assoc,reserve_step n hn]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end

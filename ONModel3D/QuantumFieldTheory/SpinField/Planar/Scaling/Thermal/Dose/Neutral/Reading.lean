module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Turns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Return

/-! Neutral replica tests on the prescribed magnetic word
space. Both angular matrices are fixed by the recovered law.
No choice of a charged channel or a three-point function occurs
in the measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Leg (Magnetic Geometry)
open Selection.Threshold (Fiber)
open Mirror (singlet)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {P : Fiber.{0,0}} {Ω : P.E}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {Q : FieldLaw 2} {μ : Spectrum}

structure Reading (K : Kernel 2) (Δ d : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  place : E →ₗᵢ[ℝ] Magnetic K Δ
  family : Set E
  projected : Projection family
  spin : ∀ x ∈ family, place x ∈ Leg.Insert.neutral K Δ
  stable : ∀ i : Fin 3, ∀ x ∈ family, ∃ y ∈ family, place y = Leg.flip K Δ i (place x)
  index : ℕ → Type
  state : ∀ k, index k → E
  inside : ∀ k i, state k i ∈ family
  initial : ∀ i, ∃ a : ℝ, state 0 i = a • Dipole.source place
  total : ∀ x, (∀ k i, ⟪x,state k i⟫_ℝ = 0) → x = 0
  insert : ∀ k i, ∃ (q : index 0) (p : index k) (a b : ℝ) (z : E), a ≠ 0 ∧ z ∈ family ∧
    Nonempty (Replica.Insert (generated family) (state 0 q) (state k p) (state (k+1) i) z a b)
  smooth : ∀ i n b, Nonempty
    (Replica.Smooth (generated family) family (Leg.Insert.matrix place d i n b))

variable [FiniteDimensional ℝ E] (A : Reading K Δ d E)

theorem Reading.spans : Submodule.span ℝ A.family = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← total_of_orthogonal A.state A.total]
  refine Submodule.span_mono ?_
  rintro _ ⟨k,i,rfl⟩
  exact A.inside k i

theorem Reading.neutral (x : E) : A.place x ∈ Leg.Insert.neutral K Δ := by
  have hs : Submodule.span ℝ A.family ≤
      (Leg.Insert.neutral K Δ).comap A.place.toLinearMap :=
    Submodule.span_le.mpr (fun _ h => A.spin _ h)
  exact hs (show x ∈ Submodule.span ℝ A.family by rw [A.spans]; trivial)

def Reading.words : Words (generated A.family) (Dipole.source A.place) := by
  refine Replica.words A.index A.state (fun k i => (generates A.family).inside (A.inside k i))
    A.initial (total_of_orthogonal A.state A.total) ?_
  intro k i
  obtain ⟨q,p,a,b,z,ha,hz,h⟩ := A.insert k i
  exact ⟨q,p,a,b,z,ha,(generates A.family).inside hz,h⟩

theorem Reading.acute : Acute (generated A.family) := A.projected.acute (generates A.family)

theorem Reading.visible [Nontrivial E] : Dipole.source A.place ≠ 0 :=
  A.words.dipole_ne A.acute

open NonGaussian (betaChi)

variable {ν : Collision.State} {B : LatticeFamily} {p : RealTest} {hB : IsRawField B}
    {u : ℕ → ℕ} {L : Bond.Line Q} {e : ℝ}

theorem Reading.simple (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hB p) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν B p u Q)
    (r : Bond.Radial Q Δ μ) (hd : L.Dimension e) (hu : L.Dominates μ)
    (A : Reading r.K Δ d E) (he : ∀ x, Eigen (magneticExtension r.K) Δ d (A.place x))
    (h₀ : 0 < d) (hl : d ≤ e) : Module.finrank ℝ E ≤ 1 := by
  have hg := Leg.geometry hν hp hb h r
  obtain ⟨R,hr⟩ := turns_of_image hg A.place A.spans A.stable
  have hs := Dipole.source_fixed hg R A.place hr
  obtain ⟨H⟩ := Leg.Insert.axis hν hp hb ht h r hd hu A.place A.neutral he h₀ hl R hr A.smooth
  exact Neutral.simple A.words H (generates A.family) A.acute hs h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end

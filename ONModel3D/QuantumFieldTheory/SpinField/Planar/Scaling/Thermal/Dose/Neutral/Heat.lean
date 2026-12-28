module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Projection

/-! Read the radial energy of the first singlet from diagonal
one-step and two-step tests on generators. Only that band must
be compared with the magnetic space. -/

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

def Heat (J : singlet P Ω d →ₗᵢ[ℝ] Magnetic K Δ) (S : Set (singlet P Ω d)) : Prop :=
  let T := flow (magneticExtension K) Δ (Real.exp (-1))
  ∀ x ∈ S, ⟪J x,T (J x)⟫_ℝ = ⟪x.val,P.heat x.val⟫_ℝ ∧ ‖T (J x)‖^2 = ‖P.heat x.val‖^2

theorem First.eigen (hf : First P Ω d) (hv : P.heat Ω = Ω)
    (hi : ∀ y ∈ P.invariant, P.heat y ∈ P.invariant) (h : Geometry K Δ)
    {J : singlet P Ω d →ₗᵢ[ℝ] Magnetic K Δ} {A : Set (singlet P Ω d)}
    (ht : Submodule.span ℝ A = ⊤) (ha : Heat J A) (x : singlet P Ω d) :
    Eigen (magneticExtension K) Δ d (J x) := by
  let T := flow (magneticExtension K) Δ (Real.exp (-1))
  let L := (Selection.Threshold.level T d).comap J.toLinearMap
  have hm : Submodule.span ℝ A ≤ L := by
    refine Submodule.span_le.mpr fun y hy => ?_
    change J y ∈ Selection.Threshold.level T d
    apply Module.End.mem_eigenspace_iff.mpr
    change T (J y) = Real.exp (-d) • J y
    obtain ⟨h₁,h₂⟩ := ha y hy
    change ⟪J y,T (J y)⟫_ℝ = _ at h₁
    change ‖T (J y)‖^2 = _ at h₂
    rw [hf.level hv hi y.property,real_inner_smul_right,real_inner_self_eq_norm_sq] at h₁
    rw [hf.level hv hi y.property,norm_smul_of_nonneg (Real.exp_pos _).le] at h₂
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,h₂,real_inner_smul_right,real_inner_comm,h₁,
      norm_smul_of_nonneg (Real.exp_pos _).le,J.norm_map]
    change (Real.exp (-d)*‖y‖)^2 - 2 * (Real.exp (-d) * (Real.exp (-d)*‖y‖^2)) +
      (Real.exp (-d)*‖y‖)^2 = 0
    ring
  exact (Sphere.level_iff h.conformal h.bounded).mp
    (hm (show x ∈ Submodule.span ℝ A by rw [ht]; trivial))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end

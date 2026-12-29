module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Trial
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A bounded local word and its adjoint have two complex readings
against a fixed external leg. Their joint range is already closed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open MeasureTheory Margin Vacuum ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open Projection (trials leg Inside phaseFactor)
open Projection.Inversion (region future)
open Transfer (past)
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {N : VonNeumannAlgebra E} {Ω x : E} {z : Y}

def readings (N : VonNeumannAlgebra E) (Ω x : E) : Submodule ℂ (ℂ × ℂ) where
  carrier := {p | ∃ A ∈ N, (⟪x,A Ω⟫_ℂ,⟪star A Ω,x⟫_ℂ) = p}
  zero_mem' := ⟨0,zero_mem N,by simp⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A+B,add_mem hA hB,by simp⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    exact ⟨c • A,N.toStarSubalgebra.smul_mem hA c,by
      simp [star_smul,mul_comm]⟩

theorem closed (N : VonNeumannAlgebra E) (Ω x : E) :
    IsClosed (readings N Ω x : Set (ℂ × ℂ)) :=
  Submodule.isClosed_of_finiteDimensional _

theorem hermitian {u v : Y} {c d : ℂ}
    (h : (⟪z,u⟫_ℂ,⟪v,z⟫_ℂ) ∈ readings N Ω x)
    (hx : d • x ∈ (localSpace N Ω).symplComp) :
    (⟪c • u + conj c • v,d • z⟫_ℂ).im = 0 := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have h₃ : ⟪A Ω,x⟫_ℂ = ⟪u,z⟫_ℂ := by rw [← inner_conj_symm,h₁,inner_conj_symm]
  have hmem := N.toStarSubalgebra.smul_mem hA c
  have hs : IsSelfAdjoint (c • A + star (c • A)) := by
    rw [IsSelfAdjoint,star_add,star_star,add_comm]
  have hy := mem_symplComp_iff.mp hx _ (selfAdjoint_mem (add_mem hmem (star_mem hmem)) hs Ω)
  change (⟪c • A Ω + star (c • A) Ω,d • x⟫_ℂ).im = 0 at hy
  rw [star_smul,smul_apply,inner_smul_right,inner_add_left,
    inner_smul_left,inner_smul_left,h₃,h₂] at hy
  rwa [inner_smul_right,inner_add_left,inner_smul_left,inner_smul_left]

variable {G : Ground E} {σ : Measure EnergyPoint} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    {A : JointField 2 Y (Fin 2)} {Δ : ℝ}

def Matches (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (A : JointField 2 Y (Fin 2)) : Prop :=
  ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, HasCompactSupport ⇑f →
    (⟪leg A 0 f,A.vector w⟫_ℂ,⟪A.vector (A.starWord w),leg A 0 f⟫_ℂ) ∈
      readings (G.net.alg (wedgeCoordinates '' past 1)) G.vacuum (J (spectralLeg σ f))

theorem Matches.orthogonal (hm : Matches G J A)
    (hf : ∀ F : RealTest, Inside future F → phaseFactor Δ • J (spectralLeg σ F) ∈
      (network G (wedgeCoordinates '' past 1)).symplComp) :
    ∀ y ∈ trials A region, ∀ F, Inside future F → (⟪y,phaseFactor Δ • leg A 0 F⟫_ℂ).im = 0 := by
  rintro _ ⟨w,hw,c,rfl⟩ F hF
  exact hermitian (hm w hw F hF.1) (hf F hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end

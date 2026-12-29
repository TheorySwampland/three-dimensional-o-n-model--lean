module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground

/-! The neutral subspace with the vacuum removed is closed and
invariant. Its bottom energy can initially be zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

def centered (K : Kernel 2) (Δ : ℝ) :=
  neutral K Δ ⊓ (ℝ ∙ vacuum K Δ)ᗮ

theorem centered_iff : x ∈ centered K Δ ↔ x ∈ neutral K Δ ∧ ⟪x,vacuum K Δ⟫_ℝ = 0 := by
  rw [centered,Submodule.mem_inf,Submodule.mem_orthogonal_singleton_iff_inner_left]

theorem centered_closed (K : Kernel 2) (Δ : ℝ) :
    IsClosed (centered K Δ : Set (Magnetic K Δ)) :=
  (Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)

instance (K : Kernel 2) (Δ : ℝ) : CompleteSpace (centered K Δ) :=
  (centered_closed K Δ).completeSpace_coe

def front (K : Kernel 2) (Δ d : ℝ) :=
  centered K Δ ⊓ Band (magneticExtension K) Δ d

structure Bottom (K : Kernel 2) (Δ d : ℝ) : Prop where
  nonneg : 0 ≤ d
  below : ∀ b : ℝ, 0 ≤ b → b < d → front K Δ b = ⊥

variable (p : Profile K Δ)
include p

theorem centered_flow (t : ℝ) (ht : UnitRadius t) (x : Magnetic K Δ)
    (hx : x ∈ centered K Δ) :
    flow (magneticExtension K) Δ t x ∈ centered K Δ := by
  rw [centered_iff] at hx ⊢
  refine ⟨p.flow_neutral ht hx.1,?_⟩
  rw [flow_symm p.geometry.conformal p.geometry.bounded ht,flow_vacuum p.geometry ht,hx.2]

theorem centered_cut (d : ℝ) (hx : x ∈ centered K Δ) :
    Energy.cut p.geometry.conformal p.geometry.bounded d x ∈ front K Δ d :=
  ⟨Energy.cut_invariant p.geometry.conformal p.geometry.bounded d
    (centered_closed K Δ) (centered_flow p) hx,
    Energy.cut_mem p.geometry.conformal p.geometry.bounded _ _⟩

theorem centered_flip (i : Fin 3) (hx : x ∈ centered K Δ) :
    Thermal.Dose.Leg.flip K Δ i x ∈ centered K Δ := by
  rw [centered_iff] at hx ⊢
  refine ⟨flip_neutral p.geometry i hx.1,?_⟩
  have h := p.geometry.flip_inner i x (vacuum K Δ)
  rwa [flip_vacuum p.geometry,hx.2] at h

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

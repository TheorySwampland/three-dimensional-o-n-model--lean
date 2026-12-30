module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Window

/-! The axial window inequality makes the differentiated reading constant on a maximizing orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Equator.Rigid (line Network)
open Infrared (cluster)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D : ℝ}

open MeasureTheory
open Equator.Rigid.Special.Axis (network_maximum)
open Equator.Rigid.Special.Axis.Poisson (target)
open Equator.Rigid.Special.Axis.Transfer (Windows)

/-- The physical spectrum of the time derivative of the scalar, in magnetic units. -/
def Reading {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} (h : Bounds B F D) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (N : ℝ → Network E) (σ : Measure ℝ) (Y : ℝ → (ℝ → ℝ) → E) (C : ℝ),
    σ ≤ ENNReal.ofReal C • Equator.Rigid.Special.Axis.Spectral.weight 8 ∧ Windows σ N Y ∧
      ∀ s, target 8 1 σ s = Real.exp (8*s) * ‖h.vector (Real.exp s)‖^2

theorem Reading.fixed {L : TensorFamily (cluster P G) D} {hQ : Q ∈ cluster P G}
    (h : Reading (L.bound Q hQ)) (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (hm : ∀ s, L.detection (action s Q) ≤ L.detection Q) :
    ∀ s, L.detection (action s Q) = L.detection Q := by
  obtain ⟨_,_,_,_,_,σ,_,_,hcap,hw,hread⟩ := h
  have he (s : ℝ) : L.detection (action s Q) = target 8 1 σ s :=
    (L.detection_exp hS hg ho.strict.gap hc hC hsub hQ (ho.invariant hQ) s).trans (hread s).symm
  have hz := he 0
  rw [ho.action_zero hQ] at hz
  have hmax (s : ℝ) : target 8 1 σ s ≤ target 8 1 σ 0 := by
    rw [← he s,← hz]
    exact hm s
  have ht := network_maximum (by norm_num : (0:ℝ) < 8) one_pos hcap hmax
    hw.gram hw.local_support hw.approximants
  exact fun s => (he s).trans ((ht s).trans hz.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient
end

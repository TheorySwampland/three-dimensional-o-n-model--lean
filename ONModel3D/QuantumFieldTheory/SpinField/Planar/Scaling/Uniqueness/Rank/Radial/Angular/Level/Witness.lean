module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground.Trace

/-! A balanced sheet with nonzero centered projection witnesses any occupied level. -/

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
open Thermal.Dose.Neutral.Fourier (charge)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d : ℝ}

theorem witness (p : Profile K Δ) (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1)
    (hn : front K Δ d ≠ ⊥) :
    ∃ a : Sheet, charge a.q = 0 ∧
      let x := a.value K Δ - ⟪a.value K Δ,vacuum K Δ⟫_ℝ • vacuum K Δ
      x ∈ centered K Δ ∧ Energy.cut p.geometry.conformal p.geometry.bounded d x ≠ 0 := by
  let _ := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨y,hy⟩ := exists_ne (0 : front K Δ d)
  obtain ⟨hn',hΩ⟩ := centered_iff.mp y.property.1
  by_contra h
  have hl : neutral K Δ ≤ (ℝ ∙ y.val)ᗮ := by
    rw [neutral_eq]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨a,ha,rfl⟩
    let x := a.value K Δ - ⟪a.value K Δ,vacuum K Δ⟫_ℝ • vacuum K Δ
    have hx : x ∈ centered K Δ := by
      refine centered_iff.mpr ⟨(neutral K Δ).sub_mem ?_
        ((neutral K Δ).smul_mem _ (Wedge.Ground.vacuum_mem K Δ)),?_⟩
      · rw [neutral_eq]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,rfl⟩)
      unfold x
      rw [inner_sub_left,real_inner_smul_left,hv,mul_one,sub_self]
    have hz : Energy.cut p.geometry.conformal p.geometry.bounded d x = 0 :=
      Classical.byContradiction fun hc => h ⟨a,ha,hx,hc⟩
    have hp := Energy.cut_perp p.geometry.conformal p.geometry.bounded d x y.val y.property.2
    rw [hz,sub_zero] at hp
    unfold x at hp
    rw [inner_sub_right,real_inner_smul_right,hΩ,mul_zero,sub_zero] at hp
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ((real_inner_comm _ _).trans hp)
  have hz := hl hn'
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_self_eq_zero] at hz
  exact hy (Subtype.ext hz)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

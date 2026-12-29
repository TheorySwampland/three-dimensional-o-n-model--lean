module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Action
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Polarization of the real cosine pairing into the two charge
orientations. A bounded action is determined by its entries on words. -/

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

variable {P : Slice s}

theorem real_right (g : Geometry K Δ) (a b : Sheet) :
    ⟪a.value K Δ,b.value K Δ⟫_ℝ =
      (gram K Δ a b + gram K Δ a b.conjugate) / 2 := by
  rw [← signed_gram g,← signed_gram g,signed_conjugate,
    WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  simp only [Sheet.value,signed,WithLp.ofLp_toLp,inner_neg_right]
  ring

theorem real_left (g : Geometry K Δ) (a b : Sheet) :
    ⟪a.value K Δ,b.value K Δ⟫_ℝ =
      (gram K Δ a b + gram K Δ a.conjugate b) / 2 := by
  rw [real_inner_comm,real_right g,← signed_gram g,← signed_gram g,
    ← signed_gram g,← signed_gram g,real_inner_comm (signed K Δ a) (signed K Δ b),
    real_inner_comm (signed K Δ a.conjugate) (signed K Δ b)]

theorem Action.entry (A : Action K Δ P) (g : Geometry K Δ) (a b : Sheet) :
    ⟪A.map (a.value K Δ),b.value K Δ⟫_ℝ =
      (gram K Δ (P.push a) b + gram K Δ (P.push a) b.conjugate +
        gram K Δ (P.push a.conjugate) b + gram K Δ (P.push a.conjugate) b.conjugate) / 4 := by
  rw [A.acts,real_inner_smul_left,inner_add_left,real_right g,real_right g]
  ring

theorem Action.transfer {r : ℝ} {Q : Slice r} (A : Action K Δ P)
    (B : Action K Δ Q)
    (h : ∀ a b : Sheet, ⟪A.map (a.value K Δ),b.value K Δ⟫_ℝ =
      ⟪a.value K Δ,B.map (b.value K Δ)⟫_ℝ) (x y : Magnetic K Δ) :
    ⟪A.map x,y⟫_ℝ = ⟪x,B.map y⟫_ℝ := by
  have hv (a : Sheet) (w : Magnetic K Δ) (hw : w ∈ region K Δ) :
      ⟪A.map (a.value K Δ),w⟫_ℝ = ⟪a.value K Δ,B.map w⟫_ℝ := by
    refine ContinuousLinearMap.eqOn_closure_span (f := innerSL ℝ (A.map (a.value K Δ)))
      (g := (innerSL ℝ (a.value K Δ)).comp B.map)
      (s := Set.range fun a : Sheet => a.value K Δ) ?_ hw
    rintro _ ⟨b,rfl⟩
    exact h a b
  have hu (z w : Magnetic K Δ) (hz : z ∈ region K Δ) (hw : w ∈ region K Δ) :
      ⟪w,A.map z⟫_ℝ = ⟪B.map w,z⟫_ℝ := by
    refine ContinuousLinearMap.eqOn_closure_span (f := (innerSL ℝ w).comp A.map)
      (g := innerSL ℝ (B.map w))
      (s := Set.range fun a : Sheet => a.value K Δ) ?_ hz
    rintro _ ⟨a,rfl⟩
    exact (real_inner_comm _ _).trans ((hv a w hw).trans (real_inner_comm _ _))
  have he := hu _ _ ((region K Δ).starProjection_apply_mem x)
    ((region K Δ).starProjection_apply_mem y)
  rw [A.restrict,B.restrict,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (A.inside x),
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (B.inside y)] at he
  exact (real_inner_comm _ _).trans (he.trans (real_inner_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end

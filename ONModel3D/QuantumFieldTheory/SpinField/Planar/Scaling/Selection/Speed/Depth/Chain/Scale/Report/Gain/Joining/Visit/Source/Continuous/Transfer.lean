module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Closure
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Apply separation in the quotient by the closed subspace. Each algebraic dual coordinate of a finite sample has one representative in the original Banach space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

open Filter Module
open Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Classical Topology

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ι → MvPowerSeries ι ℝ} {g : κ → (ι → ℝ) → ℝ}
    {u : (ι → ℝ) → E} {z : ι → ℝ}

variable {X : Type} [TopologicalSpace X] [CompleteSpace E]

theorem dual_zero {V : Type} [AddCommGroup V] [Module ℝ V] {w : V}
    (h : ∀ f : Dual ℝ V, f w = 0) : w = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℝ w).mp h

theorem transfer (hu : AnalyticAt ℝ u 0) (ht : Tested Z u z)
    (L : X → E →L[ℝ] ℝ) {S : Set X} {B : ℝ}
    (hb : ∀ x ∈ S, ∀ v, ‖L x v‖ ≤ B * ‖v‖)
    (hc : ∀ M : ℕ, ∀ μ : Dual ℝ (Letter.Period.Separated.Quotient Z M),
      ContinuousOn (fun x => μ (Germ.sample Z M (L x ∘ u))) S) :
    ContinuousOn (fun x => L x (u z)) S := by
  let D := regular L S
  have hD : IsClosed (D : Set E) := closed L hb
  refine (Submodule.Quotient.mk_eq_zero D).mp ?_
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  refine ht (f.comp D.mkQL) fun M => dual_zero fun μ => ?_
  obtain ⟨v,hv⟩ := Germ.sample_linear Z M hu μ
  have hv' : v ∈ D := (hc M μ).congr (fun x _ => (hv (L x)).symm)
  rw [hv,ContinuousLinearMap.comp_apply,show D.mkQL v = 0 from
    (Submodule.Quotient.mk_eq_zero D).mpr hv',map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end

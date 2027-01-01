module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Adjoin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Law

/-! The strict first-order formula identifies the linear
high-sector contribution used in the analytic family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {J : F →L[ℝ] E} {A : E →L[ℝ] E}
    {start : ℝ → F → E × V} {step : ℝ → E × V → E × V}


theorem enlarge (a : Multi.Law J A b γ start step) (hd : d.Bounds C b D γ)
    (hC : 1 ≤ C) (hb : 0 < b) (hA : ∀ j, d.A j = A) :
    ∃ R : V →L[ℝ] E × V, (d.adjoin (fun _ => R)).Bounds (C+1) b D γ ∧
      ∀ j x, fderiv ℝ (Function.uncurry step) 0 (0,x) = (d.adjoin (fun _ => R)).A j x := by
  obtain ⟨R,hR,K,hK⟩ := a.step
  have hh := Menu.partial_eq a.layer a.zero.self_of_nhds hK
  refine ⟨R,hd.adjoin hC hb (fun _ => hR),fun j x => ?_⟩
  rw [hh,Data.adjoin_apply,hA]
  rfl

theorem enlarge_sector {P : AddSubgroup E} {Q : AddSubgroup F} {Z : AddSubgroup (E × V)}
    (hd : Sustains d P Q) (he : Enlarges P Z) (R : V →L[ℝ] E × V) :
    Sustains (d.adjoin (fun _ => R)) Z Q :=
  hd.adjoin he _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end

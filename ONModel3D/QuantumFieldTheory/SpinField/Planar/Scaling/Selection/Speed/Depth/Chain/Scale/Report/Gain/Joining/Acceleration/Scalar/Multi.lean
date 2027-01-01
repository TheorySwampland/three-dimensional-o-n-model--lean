module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Adjoin

/-! The common analytic solution uses one stationary update
and a uniformly bounded family of initial graph series. -/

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


variable [CompleteSpace E] [CompleteSpace V] [CompleteSpace F]

theorem multi (a : Multi.Law J A b γ start step) (hd : d.Bounds C b D γ)
    (hC : 1 ≤ C) (hs : Budget M (C+1) b D γ) (hJ : d.J = J) (hA : ∀ j, d.A j = A)
    {f : ι → ℝ → F → E × V} (cv : Cover f)
    (S : ι → Multi.Series F (E × V)) (hS : ∀ i, f i 0 = (S i).run 0)
    (hj : ∀ i x, (S i).terms 1 (fun _ => (0,x)) = (J x,0))
    (ha : AnalyticAt ℝ (Function.uncurry step) 0) :
    ∃ R : V →L[ℝ] E × V, ∃ L s r,
      Nonempty (Common M (C+1) b D γ L s r (d.adjoin (fun _ => R)) f step) := by
  obtain ⟨R,hR,he⟩ := enlarge a hd hC hs.pos hA
  have hz (i : ι) : f i 0 0 = 0 := by rw [hS]; exact (S i).base
  refine ⟨R,common hs hR cv cv.component ha (fun i x => ?_) he hz a.zero⟩
  obtain ⟨c,hc⟩ := (S i).error (hj i)
  have hh : fderiv ℝ (Function.uncurry (f i)) 0 (0,x) = (J x,0) := by
    refine Menu.partial_eq (f := f i) (G := (ContinuousLinearMap.inl ℝ E V).comp J)
      (C := c) (cv.component i).hasStrictFDerivAt (hz i) ?_ x
    rw [hS]
    exact hc
  rw [hh,← hJ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Sector
import Mathlib.Tactic.FinCases
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Analytic

/-! Solve simultaneously for every member of the family.
Both analytic radii are fixed before any coordinate is read. -/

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

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}

variable {seed : ι → ℝ → F → E} {step : ℝ → E → E}



structure Common (M : ℕ) (C b D γ L s r : ℝ) (d : Data E F)
    (seed : ι → ℝ → F → E) (step : ℝ → E → E) where
  differential : ∀ j x, fderiv ℝ (Function.uncurry step) 0 (0,x) = d.A j x
  first : Cover seed
  later : Cover (fun _ : ι => step)
  curve : Curve M C b D γ L s r (indexed d ι) (parallel seed) (parallel (fun _ => step))

variable [CompleteSpace E] [CompleteSpace F]

theorem common (hs : Budget M C b D γ) (hb : d.Bounds C b D γ)
    (p : Cover seed)
    (hi : ∀ i, AnalyticAt ℝ (Function.uncurry (seed i)) 0)
    (ha : AnalyticAt ℝ (Function.uncurry step) 0)
    (hj : ∀ i x, fderiv ℝ (Function.uncurry (seed i)) 0 (0,x) = d.J x)
    (he : ∀ j x, fderiv ℝ (Function.uncurry step) 0 (0,x) = d.A j x)
    (hz : ∀ i, seed i 0 0 = 0) (hu : ∀ᶠ t in 𝓝 (0:ℝ), step t 0 = 0) :
    ∃ L s r, Nonempty (Common M C b D γ L s r d seed step) := by
  obtain ⟨q⟩ := repeated step ha ι
  have h₁ (x : Sheet ι F) :
      fderiv ℝ (Function.uncurry (parallel seed)) 0 (0,x) = (indexed d ι).J x := by
    exact lp.ext (funext fun i => (partial_apply p i (hi i) x).trans (hj i _))
  have h₂ (j : ℕ) (x : Sheet ι E) :
      fderiv ℝ (Function.uncurry (parallel (fun _ : ι => step))) 0 (0,x) =
        (indexed d ι).A j x := by
    exact lp.ext (funext fun i => (partial_apply q i ha x).trans (he j _))
  obtain ⟨L,s,r,⟨c⟩⟩ := analytic hs (indexed_bounds ι hs.nonneg hs.pos hb)
    p.expansion.analyticAt q.expansion.analyticAt h₁ h₂ (parallel_zero seed hz)
    (hu.mono fun _ ht => parallel_zero _ (fun _ => ht))
  exact ⟨L,s,r,⟨⟨he,p,q,c⟩⟩⟩

theorem common_series (hs : Budget M C b D γ) (hb : d.Bounds C b D γ)
    (S : ι → Multi.Series F E) (hB : 0 < B) (hS : ∀ i n, ‖(S i).terms n‖ ≤ B^n)
    (hj : ∀ i x, (S i).terms 1 (fun _ => (0,x)) = d.J x)
    (ha : AnalyticAt ℝ (Function.uncurry step) 0)
    (he : ∀ j x, fderiv ℝ (Function.uncurry step) 0 (0,x) = d.A j x)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), step t 0 = 0) :
    ∃ L s r, Nonempty (Common M C b D γ L s r d (fun i => (S i).run) step) := by
  obtain ⟨p⟩ := uniform S hB hS
  refine common hs hb p (fun i => (S i).expansion.analyticAt) ha ?_ he (fun i => (S i).base) hu
  intro i x
  rw [(S i).expansion.fderiv_eq,continuousMultilinearCurryFin1_apply]
  exact (congrArg ((S i).terms 1) (funext fun j => by fin_cases j; rfl)).trans (hj i x)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end

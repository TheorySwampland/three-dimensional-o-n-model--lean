module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Exterior
import Mathlib.Tactic.Ring

/-! A product of primary factors has logarithmic rate equal to the
sum of the magnetic rates. The formula also covers an empty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve

open QFTInfra.Foundation QFTInfra.CFT Critical MeasureTheory Filter Metric
open scoped Topology ContDiff

open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Packing (sites)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Planar.Stress.Multiple.Expansion.Window (Block)

variable {R ρ t : ℝ} {u : Slots} {b : Block}
    {ι : Type} {A D : Planar.Stress.Multiple.Expansion.Window.Table ι}

variable {n : ℕ} {x : Config 2 n} {S : ℝ}

def multiplier (Δ S t : ℝ) (x : Config 2 n) := ∏ i, Window.factor Δ S t (x i)

theorem parameter_smooth (i : Fin n) :
    ContDiff ℝ ∞ (fun p : ℝ × Config 2 n => (p.1,p.2 i)) :=
  contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin n => Point 2) i).comp contDiff_snd)

theorem multiplier_smooth (Δ : ℝ) (hS : 0 < S) (hx : ∀ i, x i 0 ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Config 2 n => multiplier Δ S p.1 p.2) (t,x) := by
  unfold multiplier
  refine contDiffAt_prod (f := fun (i : Fin n) (p : ℝ × Config 2 n) => Window.factor Δ S p.1 (p.2 i))
    (t := Finset.univ) fun i _ => ?_
  exact (Window.factor_smooth Δ hS (hx i) t).comp (t,x) (f := fun p : ℝ × Config 2 n => (p.1,p.2 i))
    (parameter_smooth i).contDiffAt

private theorem product_derivative {f : Fin n → ℝ → ℝ} {rate : Fin n → ℝ}
    (h : ∀ i, HasDerivAt (f i) (f i t * rate i) t) (s : Finset (Fin n)) :
    HasDerivAt (fun r => ∏ i ∈ s, f i r) ((∏ i ∈ s, f i t) * ∑ i ∈ s, rate i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1:ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    refine ((h i).mul ih).congr_deriv ?_
    ring

theorem multiplier_deriv (Δ : ℝ) (hS : 0 < S) (hx : ∀ i, x i 0 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => multiplier Δ S s x)
      (multiplier Δ S t x * ∑ i, primaryRate Δ (velocity S) (Cap.transport S t (x i))) t :=
  product_derivative (f := fun i s => Window.factor Δ S s (x i))
    (rate := fun i => primaryRate Δ (velocity S) (Cap.transport S t (x i)))
    (fun i => Window.factor_deriv Δ hS (hx i) t) Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Curve
end

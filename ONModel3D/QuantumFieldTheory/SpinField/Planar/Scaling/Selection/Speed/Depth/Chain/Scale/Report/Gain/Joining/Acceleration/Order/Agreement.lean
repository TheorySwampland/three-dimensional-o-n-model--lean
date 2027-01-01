module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A linear readout at a selected coordinate detects no
difference of coefficients within the prescribed range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


open Translation

theorem evaluate (ℓ ℓ' : E →L[ℝ] ℝ) (h : (x,y) ∈ link a b U)
    (hx : AnalyticAt ℂ (read a ℓ ∘ x) 0) (hy : AnalyticAt ℂ (read b ℓ' ∘ y) 0)
    (he : ∀ z ∈ U, ℓ z.1 = ℓ' z.2) :
    jet (read a ℓ ∘ x) k = jet (read b ℓ' ∘ y) k := by
  obtain ⟨u,v,hu,hv,_,_,hm⟩ := h
  dsimp only at hu hv
  have hxy : read a ℓ ∘ x =ᶠ[𝓝 (0:ℂ)] read b ℓ' ∘ y := by
    apply (hx.frequently_eq_iff_eventually_eq hy).mp
    apply real_tendsto.frequently
    refine ((hm.filter_mono nhdsWithin_le_nhds).mono fun t ht => ?_).frequently
    change read a ℓ (x t) = read b ℓ' (y t)
    rw [hu,hv,read_real,read_real]
    exact congrArg Complex.ofReal (he _ ht)
  rw [jet,jet,coeff,coeff,hxy.iteratedDeriv_eq k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end

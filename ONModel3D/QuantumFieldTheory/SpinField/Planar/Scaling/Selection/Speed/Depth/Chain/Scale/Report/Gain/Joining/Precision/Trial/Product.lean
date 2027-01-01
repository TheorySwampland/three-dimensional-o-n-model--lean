module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Lift complete child words to a test of a product of local
graph entries. The test can couple every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {I A W : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype W]
    {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem graph_sum {J : I → Type} [∀ i, Fintype (J i)]
    (O : ContinuousMultilinearMap ℝ E ℝ)
    (q : ∀ i, J i → E i) (f : ∀ i, J i → ℝ) :
    O (fun i => ∑ w, f i w • q i w) =
      ∑ w : ∀ i, J i, (∏ i, f i (w i)) * O (fun i => q i (w i)) := by
  rw [O.map_sum (fun i w => f i w • q i w)]
  refine sum_congr rfl fun w _ => ?_
  exact O.map_smul_univ (fun i => f i (w i)) (fun i => q i (w i))

def raw (q : ∀ i, W → E i) (f : I → W → ℝ) (K : W → Law A) (i : I) (a : A) :=
  ∑ w, (f i w * (K w).mass a) • q i w

theorem raw_value (O : ContinuousMultilinearMap ℝ E ℝ) (q : ∀ i, W → E i)
    (f : I → W → ℝ) (K : W → Law A) (g : (I → A) → ℝ) :
    (∑ a, O (fun i => raw q f K i (a i)) * g a) =
      ∑ w : I → W, O (fun i => q i (w i)) * (∏ i, f i (w i)) *
        (Law.array (fun i => K (w i))).mean g := by
  have he (a : I → A) : O (fun i => raw q f K i (a i)) =
      ∑ w : I → W, ((∏ i, f i (w i)) * ∏ i, (K (w i)).mass (a i)) *
        O (fun i => q i (w i)) := by
    unfold raw
    rw [graph_sum (J := fun _ => W) O q (fun i x => f i x * (K x).mass (a i))]
    exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib]
  simp only [he,sum_mul,Law.mean,Law.array,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end

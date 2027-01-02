module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Names
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
import Mathlib.Tactic.Linarith

/-! Count arbitrary occupied cells without extending them to a common ancestor level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical
open Product (Spot bill)
open Network.Volume (diameter)
open Product (diameterAt)
open Experiment (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ}

theorem cells_le (hm : 0 < m) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C > (0:ℝ), ∀ {I : Type} [Fintype I] (p : I → Spot) (d : I → ℕ) (t : ℝ),
      4 ≤ t → ∀ (T : Finset (ℕ × Site)) (a : ℕ → ℝ),
      (∀ j, 0 < a j) → (∀ j, a (j+1) = a j * (width m:ℝ)) →
      (∀ w ∈ T, a w.1 ≤ H * diameterAt p ∧
        ∃ i, dist (axis (a w.1) w.2) (p i).x ≤ H*a w.1 ∧ (p i).size t (d i) ≤ H*a w.1) →
      (T.card:ℝ) ≤ C * (bill p + Real.log t * (∑ i, d i : ℕ)) := by
  let c := 2*H+2
  have hc : 1 ≤ c := by unfold c; linarith only [hH]
  have hHc : H ≤ c := by unfold c; linarith only [hH]
  refine ⟨margin c / credit c,div_pos (margin_pos hc) (credit_pos (zero_lt_one.trans_le hc)),?_⟩
  intro I _ p d t ht T a ha hr hT
  refine envelope ha (ratio hm ha hr) hc ht ?_ ?_
  · intro w hw
    obtain ⟨i,hd,hs⟩ := (hT w hw).2
    refine ⟨i,hs.trans (mul_le_mul_of_nonneg_right hHc (ha w.1).le),?_⟩
    unfold c
    linarith only [hd]
  exact fun w hw => (hT w hw).1.trans
    (mul_le_mul_of_nonneg_right hHc (Network.Volume.diameter_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end

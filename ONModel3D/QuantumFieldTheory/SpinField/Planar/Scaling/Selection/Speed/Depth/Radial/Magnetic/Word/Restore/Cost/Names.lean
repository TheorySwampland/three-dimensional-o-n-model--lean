module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price the actual integer names of a finite family of annular observations. The rate depends only on the fixed size of the windows. -/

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
open Experiment (Layout)
open Shield.Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index index_mem)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {m ℓ l : ℕ} {b : ℕ → ℝ} {L : Layout m} {A : Finset L.Index}

theorem names_le (hm : 0 < m) (H : ℝ) (hH : 1 ≤ H) :
    ∃ C > (0:ℝ), ∀ {I : Type} [Fintype I] (p : I → Spot) (d : I → ℕ) (t : ℝ),
      4 ≤ t → ∀ {L : Layout m} (ℓ l : ℕ) (A : Finset L.Index) (a : ℕ → ℝ),
      (∀ j, 0 < a j) → (∀ j, a (j+1) = a j * (width m:ℝ)) →
      a l ≤ H * diameter (fun i => (p i).y) (fun i => (p i).R) →
      (∀ x ∈ A, ∃ i, dist (axis (a (L.level x)) (L.slot x)) (p i).x ≤ H*a (L.level x) ∧
        (p i).size t (d i) ≤ H*a (L.level x)) →
      ((names L ℓ l A).card:ℝ) ≤ C * (bill p + Real.log t * (∑ i, d i : ℕ)) := by
  let c := 2*H+4
  have hc : 1 ≤ c := by unfold c; linarith only [hH]
  have hHc : H ≤ c := by unfold c; linarith only [hH]
  refine ⟨margin c / credit c,div_pos (margin_pos hc) (credit_pos (zero_lt_one.trans_le hc)),?_⟩
  intro I _ p d t ht L ℓ l A a ha hr hD hA
  have hg := ratio hm ha hr
  have hmono := increasing ha hg
  refine envelope ha hg hc ht ?_ ?_
  · intro w hw
    obtain ⟨x,hx,hxw,_,hd⟩ := named ha hr hw
    obtain ⟨i,hi,hs⟩ := hA x hx
    have hl := mul_le_mul_of_nonneg_left (hmono hxw) (zero_le_one.trans hH)
    refine ⟨i, (hs.trans hl).trans (mul_le_mul_of_nonneg_right hHc (ha w.1).le),?_⟩
    unfold c
    linarith only [hd,hi,hl,dist_triangle (axis (a w.1) w.2)
      (axis (a (L.level x)) (L.slot x)) (p i).x]
  · intro w hw
    obtain ⟨_,_,_,hl,_⟩ := named ha hr hw
    exact (hmono hl).trans (hD.trans
      (mul_le_mul_of_nonneg_right hHc (Network.Volume.diameter_nonneg _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate all candidate bands and place a mirror above each enlarged test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}

namespace Grid

variable (x : Grid K n)

theorem disjoint (i : ℕ) (h : j < k) :
    Disjoint (Set.Icc ((x.core j:ℝ)/10) (10*(x.edge i j:ℝ)))
      (Set.Icc ((x.core k:ℝ)/10) (10*(x.edge i k:ℝ))) := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  linarith only [x.ordered i h,hz.2,hz'.1]

def bands (i : ℕ) : Bands K where
  gap := 10*(x.small:ℝ)
  span := x.span
  core := x.core
  edge := x.edge i
  pos := by have : 0 < x.small := x.pos.trans_le x.high; positivity
  small j := by
    have hh := x.tiny j
    exact_mod_cast (by omega : 10*(10*x.small) ≤ x.core j)
  inside := x.inside i
  bound := x.bound i
  apart j k h := by
    rcases lt_or_gt_of_ne h with h|h
    · exact x.disjoint i h
    · exact (x.disjoint i h).symm

theorem gap (i : ℕ) : 8*(x.small:ℝ) < (x.bands i).gap := by
  have h : 0 < (x.small:ℝ) := Nat.cast_pos.mpr (x.pos.trans_le x.high)
  change 8*(x.small:ℝ) < 10*(x.small:ℝ)
  linarith only [h]

theorem after (hi : i < n) (j : Fin (K^2+1)) :
    4*(x.wall i j+x.small) ≤ x.edge (i+1) j := by
  have := (x.base j).trans (x.inside i j)
  have := x.big i j
  have := x.step hi j
  omega

theorem widening (hi : i < n) (j : Fin (K^2+1)) : x.edge i j ≤ x.edge (i+1) j := by
  have := x.big i j
  have := x.step hi j
  omega

theorem room (hi : i < n) (j : Fin (K^2+1)) :
    64*(x.wall i j+1) ≤ x.height (i+1) j := by
  have := x.step hi j
  have := x.pos.trans_le (x.high.trans ((x.base j).trans (x.inside (i+1) j)))
  unfold height
  omega

theorem height_pos (i : ℕ) (j : Fin (K^2+1)) : 0 < x.height i j := by
  have := x.pos.trans_le (x.high.trans ((x.base j).trans (x.inside i j)))
  unfold height
  omega

theorem height_le (i : ℕ) (j : Fin (K^2+1)) : x.height i j ≤ x.wall i j := by
  have := x.big i j
  unfold height
  omega

theorem short (i : ℕ) (j : Fin (K^2+1)) : 256*(x.height i j+1) ≤ x.H*x.span := by
  have := (x.height_le i j).trans (x.top i j)
  have := x.spare
  have := x.span_pos
  omega

theorem covers (hm : m+1 ≤ x.H) (i : ℕ) (j : Fin (K^2+1)) :
    2*(x.edge i j + m+1) ≤ x.height i j := by
  have := hm.trans (x.high.trans ((x.base j).trans (x.inside i j)))
  unfold height
  omega

theorem wide (hm : m+1 ≤ x.H) : 2*(m+1) ≤ x.small := by
  have hs : 2 ≤ x.H := (by decide : 2 ≤ 4096).trans x.large
  rw [small,sq]
  exact Nat.mul_le_mul hs hm

theorem strip (i : ℕ) :
    2 * (x.bands i).span * (2*K) + 2 * (x.bands i).span * (2*K) ≤ x.H*x.span := by
  change 2 * x.span * (2*K) + 2 * x.span * (2*K) ≤ _
  exact (show 2 * x.span * (2*K) + 2 * x.span * (2*K) = 8*K*x.span by ring).trans_le
    (Nat.mul_le_mul_right _ x.count)

end Grid

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

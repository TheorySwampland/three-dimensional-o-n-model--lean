module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Cell

/-! # One reflected cell suffices for the whole-plane displacement bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


open UniqueCFT.Entropy
open Frequency
open Light.Plane (step)
open Angular (cellRead cellRead_represents)
open Chess (shot small price signal)

variable {s t : Finset Bit} {ν : ProbabilityMeasure Config}

/-- The sites required by the reading, including its incident bonds,
can be viewed inside the initial rectangular cell. -/
def InCell (k l : ℕ) (a : Sweep.Site) (s : Finset Bit) : Prop :=
  ∀ z ∈ incidentSites s,
    0 ≤ z 0 + a 0 ∧ z 0 + a 0 ≤ k ∧ 0 ≤ z 1 + a 1 ∧ z 1 + a 1 ≤ l

/-- The two reflected cells on each axis contain all the information
used by the spatial chessboard inequality. -/
def pair (k l L n : ℕ) (a : Sweep.Site)
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ) :
    Chess.Experiment n (4*L-1) k l :=
  shot (4*L-1) (2*L-1) (cellRead k l n a X) (cellRead k l n a Y)

set_option maxHeartbeats 800000 in
theorem of_small (hν : IsFreeBoundaryState betaChi ν)
    (k l : ℕ) (a : Sweep.Site) (hs : InCell k l a s) (ht : InCell k l a t)
    (hd : Disjoint (incidentSites s) (incidentSites t))
    (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ)
    (odd : Bool) (m L L' : ℕ) (hm : 0 < m) (hL : 100*m < L) (hl : L + 1 ≤ L')
    (h : ∀ᶠ n in atTop, ‖(small (signal odd m (pair k l L n a X Y))).trace‖ ≤
        Real.exp (price (4*L-1) k l - 16*m)) :
    ‖displaced (step hν) (Edge.digit hν s X) (Edge.digit hν t Y) odd m L'‖ ≤
      Real.exp (-(m:ℝ)) := by
  let P := tile k l a
  apply P.displaced_bound hν X Y (disjoint_of_incidentSites hd) odd m L' (by omega)
    (Real.exp_pos _).le
  have hu := P.product hd X Y
  have hv := P.product hd.symm Y X
  rw [limits,eventually_curry_iff] at hu hv ⊢
  filter_upwards [hu,hv] with j hj hj'
  have hfit (r : Finset Bit) : ∀ᶠ n in atTop, ∀ z ∈ r, z.2 < n :=
    (eventually_all_finset r).mpr fun z _ => eventually_gt_atTop _
  filter_upwards [hj,hj',h,hfit s,hfit t,Chess.experiment_gain j k l m L hm hL hl]
    with n h₁ h₂ hn hxs hyt hgain
  have hx : Chess.represents (s := 2*2^j) (k := k) (l := l) (n := n)
      (P.present (j,n) X) (cellRead k l n a X) := by
    rw [P.present_eq (j,n) hxs]
    exact cellRead_represents (2*2^j) k l n a X hxs hs
  have hy : Chess.represents (s := 2*2^j) (k := k) (l := l) (n := n)
      (P.present (j,n) Y) (cellRead k l n a Y) := by
    rw [P.present_eq (j,n) hyt]
    exact cellRead_represents (2*2^j) k l n a Y hyt ht
  exact hgain _ _ _ _ hx hy h₁ h₂ odd hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! Group a genuinely summable posterior reading into full lattice
cells. Convergence before grouping follows from the sum of the
fine pairings and the sum of the conditional covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open LocalTest Insertion Insertion.Variation
open Meet.Restart.Layer (shiftMap average)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Meet.Restart.Layer (offset_child shift_add reverse_shift advance block block_sum)
open Module

def lattice (m : ℕ) : (Site × ↥(box m)) ≃ Site where
  toFun x := child m x.1 x.2
  invFun i := (index 0 m i, offset m i)
  left_inv x := Prod.ext (mem_tile.mp (child_mem m x.1 x.2)) (offset_child m x.1 x.2)
  right_inv _ := add_sub_cancel _ _

def Reads (hh : Homogeneous q) (h : regular hk) (D : Dual ℝ (regular hk)) : Prop :=
  ∀ f : regular hk, HasSum (fun i : Site => ⟪f.val,(shiftMap hk hh i h).val⟫) (D f)

theorem grouped (hh : Homogeneous q) {h : regular hk} (ha : advance hh e h = h)
    (f : regular hk) {r : ℝ} (hr : HasSum
      (fun i : Site => ⟪f.val,(reverse e (shiftMap hk hh i h)).val⟫) r) :
    HasSum (fun i : Site => ⟪f.val,(shiftMap hk hh i h).val⟫) r := by
  have hl := (lattice m).hasSum_iff.mpr hr
  refine hl.prod_fiberwise fun i => ?_
  suffices hs : (∑ j : ↥(box m), ⟪f.val,(reverse e (shiftMap hk hh (width m • i + j.val) h)).val⟫) =
    ⟪f.val,(shiftMap hk hh i h).val⟫ by
    rw [← hs]
    exact hasSum_fintype _
  conv_rhs => rw [← ha,advance,LinearMap.comp_apply,block_sum,map_sum,map_sum,
    Submodule.coe_sum,inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [shift_add,reverse_shift]

theorem Reads.source (he : Screen e) (hh : Homogeneous q) {h : Row ι hk}
    {h₀ : h 0 = 0} (hT : Approaches (finiteWeights e h h₀) cubes.box T) {d : ι →₀ ℕ}
    (hd : d.degree = 1) (ha : advance hh e (h d) = h d)
    {D : Dual ℝ (regular hk)} (hD : Reads hh (h d) D) (f : regular hk) :
    D f - D (reverse e f) = average hk (T d f) := by
  have hs := (hD f).sub (response he hh hT hd f)
  simp only [sub_sub_cancel] at hs
  rw [← (grouped hh ha (reverse e f) hs).unique (hD _),sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Exchange.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Translation

/-! Split fine sites into an output site and a displacement. Covariance
moves the block translation through each posterior coefficient and the
remaining finite sum is exactly the input block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open MeasureTheory Filter Finset
open scoped Topology Classical RealInnerProductSpace

open Meet.Restart.Layer
open Meet.Reading.Orbit.Insertion Reference.Action
open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root.Block (width index mem_tile)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type} {h : Action.Series ι (regular hk)}
    {h₀ : Series.term 0 h = 0} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}


theorem letter_block (hh : Homogeneous q) (he : Screen e)
    (ht : Predicts (weight_box e h h₀) cubes.box T)
    (f : regular hk) (i : Site) (x y : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    HasSum (fun z => ((atLetter e i x - atLetter e i y) (T d (shiftMap hk hh z f))).val)
      (((atLetter e i x - atLetter e i y) (gradient hh e i (T d (block hk hh f)))).val) := by
  let Y := atLetter e i x - atLetter e i y
  let W (z : Site) := (Y (T d (shiftMap hk hh z f))).val
  let U (r : ↥(box m)) (z : Site) := if offset m z = r then W z else 0
  have hs (r : ↥(box m)) :
      HasSum (U r) (Y (gradient hh e i (T d (shiftMap hk hh r.val f)))).val := by
    let θ := fun u : Site => width m • u + r.val
    have hi : Function.Injective θ := by
      intro u v huv
      exact (mem_tile.mp (child_mem m u r)).symm.trans
        ((congrArg (index 0 m) huv).trans (mem_tile.mp (child_mem m v r)))
    refine (hi.hasSum_iff ?_).mp ?_
    · intro z hz
      refine ite_eq_right fun h => hz ⟨index 0 m z,?_⟩
      unfold θ
      rw [← h]
      exact add_sub_cancel _ _
    refine (letter_gradient e i x y hh (T d (shiftMap hk hh r.val f))).congr_fun ?_
    intro u
    change U r (width m • u + r.val) = _
    simp only [U,offset_child,ite_true,W,shift_add,ht.translate he hh]
    rfl
  rw [block_sum,map_sum,map_sum,map_sum,Submodule.coe_sum]
  refine (hasSum_sum (s := univ) fun r _ => hs r).congr_fun ?_
  intro z
  simp [U,W,Y]

theorem letter_sum (hh : Homogeneous q) (he : Screen e)
    (ht : Predicts (weight_box e h h₀) cubes.box T)
    (v : (ι →₀ ℕ) → regular hk) (i : Site) (x y : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    HasSum (fun z => ∑ a ∈ antidiagonal d,
      ((atLetter e i x - atLetter e i y) (T a.2 (shiftMap hk hh z (v a.1)))).val)
      (((atLetter e i x - atLetter e i y) (gradient hh e i
        (∑ a ∈ antidiagonal d, T a.2 (block hk hh (v a.1))))).val) := by
  rw [map_sum,map_sum,Submodule.coe_sum]
  exact hasSum_sum fun a _ => letter_block hh he ht (v a.1) i x y a.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Word

/-! Addresses of all private coordinates and all sensor pixels. The phase
number and the slot determine the coordinate uniquely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Recovery.Layer.Band.Tree (child child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open scoped Classical

namespace Layout

variable {m i n k : ℕ} {z : Site} (L : Layout m)

open Joining.Shield.Frontier.Letter.Physical (daughter)

def slot : L.Index → Site
  | .inl p => child m p.1.val p.2
  | .inr z => z.val.2

theorem slot_unique {j k : L.Index} (he : L.level j = L.level k)
    (hs : L.slot j = L.slot k) : j = k := by
  cases j <;> cases k
  · rename_i x y
    change child m x.1.val x.2 = child m y.1.val y.2 at hs
    have hm := mem_tile.mp (child_mem m x.1.val x.2)
    rw [hs,mem_tile.mp (child_mem m y.1.val y.2)] at hm
    have h := Subtype.ext hm.symm
    unfold child at hs
    rw [h] at hs
    exact congrArg Sum.inl (Prod.ext h (Subtype.ext (add_left_cancel hs)))
  · exact (Nat.noConfusion he)
  · exact (Nat.noConfusion he)
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Nat.succ.inj he) hs))

theorem daughter_level (z : ↥L.nodes) (d : ↥(box m)) :
    L.level (daughter L z d) = z.val.1 := by
  rcases z with ⟨⟨_|i,z⟩,hz⟩ <;> rfl

def Regular (i : ℕ) (z : Site) : Prop :=
  ∀ j, i = j+1 → ∀ d, L.down j z d = child m z d

theorem slot_daughter (z : ↥L.nodes) (h : L.Regular z.val.1 z.val.2)
    (d : ↥(box m)) : L.slot (daughter L z d) = child m z.val.2 d := by
  rcases z with ⟨⟨_|i,z⟩,hz⟩
  · rfl
  exact h i rfl d

theorem regular_below (hi : i ≤ n) (z : Site) : (L.grow n).Regular i z :=
  fun j hj d => L.below (by omega) z d

theorem regular_above (n i : ℕ) (h : L.Regular (i+1) z) :
    (L.grow n).Regular (n+(i+1)) z := by
  intro j hj d
  have h₀ : n+i = j := by omega
  subst j
  exact (L.shifted n i z d).trans (h i rfl d)

theorem regular_around (ha : L.Around i n) (hz : z ∈ box n) :
    L.Regular (i+1) z := by
  intro j hj
  cases Nat.succ.inj hj
  exact (ha z hz).2

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

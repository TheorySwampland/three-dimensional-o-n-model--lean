module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Coverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Parent

/-! Phase ranks include every strictly earlier grade at every mother
and no later grades. The local tasks therefore use exactly the
permitted mixed sensor tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)

open Layer.Spot (roots Graded Portion Slice)
variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {g : Scene L ℓ N v R o σ}
    {r₀ t₀ : ℕ} {j₀ : Fin s.length}
    {stage : Option (Fin s.length)}

namespace Scene

theorem grade_order {i j : Fin s.length} {t' : ↥L.nodes} (hi : i < j) :
    rankOf R mask (.inr (t,some i)) < rankOf R mask (.inr (t',some j)) := by
  apply order
  change 2*(i.val+1)+(if mask (.inr (t,some i)) then 0 else 1) <
    2*(j.val+1)+(if mask (.inr (t',some j)) then 0 else 1)
  split_ifs <;> omega

theorem graded (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop) (d : ℕ)
    (hu : u.val = .inr (t,some j₀)) : Graded (g.dossier d mask u) j₀ where
  parents j hj := by
    have hh := (mem_group.mp hj).1
    rcases j with p|z
    · change 0 = L.level (source u.val) at hh
      rw [hu] at hh
      exact (Nat.succ_ne_zero _ hh.symm).elim
    exact ⟨z,rfl⟩
  prior j hj l hl := by
    change Sum.inr (j,some l) ∈ past R mask u.val
    refine mem_filter.mpr ⟨mem_univ _,hj,?_⟩
    rw [hu]
    exact grade_order hl
  bound j l hl := by
    change Sum.inr (j,some l) ∈ past R mask u.val at hl
    have he := (mem_filter.mp hl).2.2
    rw [hu] at he
    exact le_of_not_gt fun h => he.not_ge (grade_order h).le

theorem parcel (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop) (d : ℕ)
    (ha : ∀ z ∈ box C, (h,z) ∈ L.nodes) (i₀ : ↥(box C))
    (hu : u.val = .inr (roots ha i₀,stage)) (ht : t₀ ≤ R)
    (hc : StatisticalMechanics.move i₀.val (box R) ⊆ box C) :
    Slice (g.dossier d mask u) ha i₀ t₀ := by
  constructor
  cases stage with
  | none => exact .inl hu
  | some j₀ =>
    refine .inr ⟨j₀,g.graded mask d hu,hu,?_,?_,?_⟩
    · intro hx
      exact (lt_irrefl _) (mem_filter.mp hx).2.2
    · intro i hi
      change Sum.inr (roots ha i) ∈ group L (source u.val) R
      rw [hu]
      exact mem_group.mpr ⟨rfl,mem_move_box.mpr ((mem_move_box.mp hi).trans (Nat.cast_le.mpr ht))⟩
    intro j hj
    change Sum.inr j ∈ group L (source u.val) R at hj
    rw [hu] at hj
    obtain ⟨h₁,h₂⟩ := mem_group.mp hj
    exact ⟨⟨j.val.2,hc h₂⟩,Subtype.ext (Prod.ext (Nat.succ.inj h₁).symm rfl)⟩

theorem covers_slot (g : Scene L ℓ N v R o σ) (hu : u.val = .inr (t,stage)) :
    StatisticalMechanics.move t.val.2 (box R) ⊆
      box (depthBox m N (cube o v R) (t.val.1+1)) := by
  have hh := g.all_slots u.property le_rfl
  rw [hu] at hh
  exact hh

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

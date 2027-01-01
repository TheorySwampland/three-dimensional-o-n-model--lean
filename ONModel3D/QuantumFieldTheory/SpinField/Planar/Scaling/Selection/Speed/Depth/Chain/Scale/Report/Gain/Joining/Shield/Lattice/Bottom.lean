module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Unread

/-! All positions of the unread part of the local box can be
resampled simultaneously. Both the pre-read pins and the outer
collar are fixed by this resampling. -/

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

open Layer.Spot (Bottom)
variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {g : Scene L ℓ N v R o σ}
    {r₀ t₀ : ℕ} {j₀ : Fin s.length}
    {stage : Option (Fin s.length)}

namespace Scene

variable {p₀ : Pixel L}

theorem bottom (g : Scene L ℓ N v R o σ)
    (hu : u.val = .inl p₀) (d : ℕ) (mask : Issue L s.length → Prop)
    (b₀ : U → B) (ht : t₀ ≤ R) (θ : ↥(box C) → Pixel L)
    (hθ : ∀ x, L.slot (.inl (θ x)) = x.val)
    (hw : StatisticalMechanics.move (L.slot (.inl p₀)) (box R) ⊆ box C) :
    Bottom (b := b₀) (g.dossier d mask u) σ θ p₀ ℓ (L.slot (.inl p₀)) t₀
      (unread (g.dossier d mask u) t₀) where
  root := hu
  label j hj := by
    change j ∈ group L (source u.val) R at hj
    rw [hu] at hj
    obtain ⟨he,hs⟩ := mem_group.mp hj
    exact ⟨⟨L.slot j,hw hs⟩,L.slot_unique he (hθ ⟨L.slot j,hw hs⟩).symm⟩
  wide j hj := by
    change Sum.inl (θ j) ∈ group L (source u.val) R
    rw [hu]
    exact mem_group.mpr ⟨rfl,by
      rw [hθ j]
      exact mem_move_box.mpr ((mem_move_box.mp hj).trans (Nat.cast_le.mpr ht))⟩
  center := by
    have hh := u.property
    rw [hu] at hh
    exact (g.reads p₀ (g.covered hh)).le
  cover j hj := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    have hh : index 0 ℓ j ∈ StatisticalMechanics.move (L.slot (source u.val)) (box t₀) :=
      by rw [hu]; exact ha
    have he : L.level (source u.val) = 0 := by rw [hu]; rfl
    have hx : j ∈ patch L ℓ (source u.val) R := by
      rw [g.whole u.property le_rfl,he]
      exact mem_move_box.mpr ((mem_move_box.mp hh).trans (Nat.cast_le.mpr ht))
    exact ⟨g.margin u.property (subset_neighborhood _ hx),
      (g.known_pin d hu b₀).mpr (Classical.byContradiction fun h => hb (mem_sdiff.mpr ⟨hh,h⟩))⟩
  outer j hj he := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    rcases mem_union.mp hj with hx|hx
    · exact h₂ ((g.known_pin d hu b₀).mp hx)
    have ht' : index 0 ℓ j ∈ StatisticalMechanics.move (L.slot (source u.val)) (box t₀) := h₁
    have hz := g.outside u.property le_rfl j hx
    have he : L.level (source u.val) = 0 := by rw [hu]; rfl
    rw [he] at hz
    exact hz (mem_move_box.mpr ((mem_move_box.mp ht').trans (Nat.cast_le.mpr ht)))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

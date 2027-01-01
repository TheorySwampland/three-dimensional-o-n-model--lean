module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Coverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Bottom

/-! At the lowest level a prefix records precisely the full angular
tiles of the earlier pixels. The queried pixel remains unread. -/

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

def previousSlots (q : Spot L n) :=
  q.past.image fun j => L.slot (source j)

def unread (q : Spot L n) (t₀ : ℕ) :=
  StatisticalMechanics.move (L.slot (source q.home)) (box t₀) \ previousSlots q

theorem raw_past (g : Scene L ℓ N v R o σ)
    (hu : u.val = .inl p₀) {j : Issue L s.length} (hj : j ∈ (g.dossier d mask u).past) :
    ∃ a, j = .inl a := by
  have hm := (g.dossier d mask u).previous _ hj
  change source j ∈ group L (source u.val) R at hm
  rw [hu] at hm
  rcases j with p|⟨z,i⟩
  · exact ⟨p,rfl⟩
  exact (Nat.succ_ne_zero _ (mem_group.mp hm).1).elim

theorem raw_pin (g : Scene L ℓ N v R o σ)
    (hu : u.val = .inl p₀)
    {j : Issue L s.length} (hj : j ∈ (g.dossier d mask u).past) :
    pins σ (source j) = tile 0 ℓ (L.slot (source j)) := by
  obtain ⟨p,rfl⟩ := g.raw_past hu hj
  have hp := (g.dossier d mask u).previous _ hj
  exact g.pins_eq u.property (forest_contains _ _ _ hp)

theorem known_pin (g : Scene L ℓ N v R o σ) (d : ℕ)
    (hu : u.val = .inl p₀) (b₀ : U → B) :
    x ∈ ((g.dossier d mask u).known σ b₀ s).pins ↔
      index 0 ℓ x ∈ previousSlots (g.dossier d mask u) := by
  constructor
  · intro hx
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
    rw [g.raw_pin hu hj] at he
    exact mem_image.mpr ⟨j,hj,(mem_tile.mp he).symm⟩
  intro hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨j,hj,by rw [g.raw_pin hu hj]; exact mem_tile.mpr he.symm⟩

theorem untouched (g : Scene L ℓ N v R o σ)
    (hu : u.val = .inl p₀) (d : ℕ) (mask : Issue L s.length → Prop) (t₀ : ℕ) :
    L.slot (.inl p₀) ∈ unread (g.dossier d mask u) t₀ := by
  refine mem_sdiff.mpr ⟨mem_move_box.mpr ?_,?_⟩
  · change dist (L.slot (.inl p₀)) (L.slot (source u.val)) ≤ t₀
    rw [hu,Issue.source,dist_self]
    exact Nat.cast_nonneg _
  intro he
  obtain ⟨j,hj,hs⟩ := mem_image.mp he
  obtain ⟨p,rfl⟩ := g.raw_past hu hj
  have hp : p = p₀ := Sum.inl.inj (L.slot_unique (j := .inl p) (k := .inl p₀) rfl hs)
  change Sum.inl p ∈ past R mask u.val at hj
  rw [hp,hu] at hj
  exact (lt_irrefl _) (mem_filter.mp hj).2.2

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Coverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Inner
import Mathlib.Tactic.Linarith

/-! The smaller geometric patch is an admissible replacement region.
Its only inputs from outside are the mother letters, and it misses
all the stopped letters on the middle ring. -/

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

open Frontier.Letter.Physical (Inner)
variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {g : Scene L ℓ N v R o σ}
    {r₀ t₀ : ℕ} {j₀ : Fin s.length}
    {stage : Option (Fin s.length)}

namespace Scene

theorem group_le (ht : t₀ ≤ R) : group L i t₀ ⊆ group L i R := by
  intro j hj
  obtain ⟨he,hw⟩ := mem_group.mp hj
  exact mem_group.mpr ⟨he,mem_move_box.mpr ((mem_move_box.mp hw).trans (Nat.cast_le.mpr ht))⟩

theorem forest_le (ht : t₀ ≤ R) : forest L i t₀ ⊆ forest L i R := by
  intro j hj
  obtain ⟨k,hk,hb⟩ := mem_forest.mp hj
  exact mem_forest.mpr ⟨k,group_le ht hk,hb⟩

theorem patch_le (ht : t₀ ≤ R) : patch L ℓ i t₀ ⊆ patch L ℓ i R := by
  intro j hj
  obtain ⟨k,hk,hb⟩ := mem_patch.mp hj
  exact mem_patch.mpr ⟨k,group_le ht hk,hb⟩

theorem internal (g : Scene L ℓ N v R o σ) (hi : allowed L ℓ N v R o i)
    (ht : t₀ ≤ R) :
    neighborhood (patch L ℓ i t₀) ⊆ L.region := by
  intro x hx
  exact g.inside _ (g.within hi ((collar_dist hx).le.trans
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr ht) le_rfl) (size_pos ..).le)))

theorem core (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop)
    (b₀ : U → B) (d : ℕ) (u : Query L s.length ℓ N v R o)
    (ht : 4*t₀ ≤ R) :
    Inner (g.dossier d mask u) σ b₀ (patch L ℓ (source u.val) t₀)
      (forest L (source u.val) t₀) := by
  have hR := g.big
  have h : t₀ ≤ R := by omega
  refine ⟨g.internal u.property h,⟨?_,?_,?_⟩,forest_contains _ _ _ (group_self _ _ _),?_⟩
  · rintro (p|z) j hj hi
    · exact (notMem_empty _ hj).elim
    obtain ⟨e,_,rfl⟩ := mem_image.mp hj
    exact forest_closed L _ _ z hi e
  · rintro (p|z) j hj
    · change j.val ∈ σ p at hj
      constructor
      · intro hp
        rw [g.pins_eq u.property (forest_le h hp)] at hj
        exact forest_pixels g.regular hp hj
      intro hx
      have hp := (g.fits (d := d) (mask := mask) u).above (.inl p) _ hj (patch_le h hx)
      rw [g.pins_eq u.property hp] at hj
      exact forest_of_patch g.regular (Nat.zero_le _) hj hx
    exact (notMem_empty _ hj).elim
  · intro i j hj hi he x y hx
    exact (g.dossier d mask u).sees σ b₀ (group_le h (forest_entry g.separate hi hj he)) hx
  refine disjoint_left.mpr fun j hj hm => ?_
  have he : (R:ℝ)*size m ℓ N (L.level (source u.val))/3 ≤
      dist (point L ℓ N (source u.val)) (point L ℓ N j) := (mem_filter.mp hm).2.2.1
  have hh : 3*((t₀:ℝ)+1) ≤ R := by
    exact_mod_cast (show 3*(t₀+1) ≤ R by omega)
  linarith only [he,forest_dist (ℓ := ℓ) (N := N) g.regular hj,
    mul_le_mul_of_nonneg_right hh (size_pos m ℓ N (L.level (source u.val))).le]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

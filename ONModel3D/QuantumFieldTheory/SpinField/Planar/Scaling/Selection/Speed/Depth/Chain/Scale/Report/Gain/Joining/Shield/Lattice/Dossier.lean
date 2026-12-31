module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each query receives a concrete raw box, all private descendants,
a report prefix and a ring of stopped letters. No exterior pixel
can read a spin in the box. -/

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

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)
variable {mask : Issue L n → Prop}
    {u w : Query L n ℓ N v R o}

namespace Scene

variable (g : Scene L ℓ N v R o σ)

include g

theorem spin (hi : allowed L ℓ N v R o i)
    (hx : dist (point L ℓ N i) (loc m ℓ N x) ≤ R*size m ℓ N (L.level i)) :
    x ∈ patch L ℓ i R := by
  obtain ⟨j,hj,hu⟩ := g.cover hi.1 (g.within hi
    (hx.trans (mul_le_mul_of_nonneg_right (by linarith) (size_pos ..).le)))
  exact patch_of_near hj hu hx

theorem node (hi : allowed L ℓ N v R o i) (hj : L.level j ≤ L.level i)
    (hd : dist (point L ℓ N i) (point L ℓ N j) ≤ R*size m ℓ N (L.level i)) :
    j ∈ forest L i R :=
  forest_of_patch g.regular hj (position_mem L ℓ j) (g.spin hi (by rw [loc,point_eq]; exact hd))

theorem pins_eq (hi : allowed L ℓ N v R o i) {p : Pixel L}
    (hp : Sum.inl p ∈ forest L i R) : σ p = L.pixels ℓ (.inl p) :=
  g.reads p (g.within hi ((forest_dist g.regular hp).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) (size_pos ..).le)))

theorem margin (hi : allowed L ℓ N v R o i) : neighborhood (patch L ℓ i R) ⊆ L.region :=
  fun x hx => g.inside x (g.within hi (collar_dist hx).le)

def middle (L : Layout m) (ℓ N R d : ℕ) (i : L.Index) :=
  (forest L i R).filter fun j => L.level j+d = L.level i ∧
    (R:ℝ)*size m ℓ N (L.level i)/3 ≤ dist (point L ℓ N i) (point L ℓ N j) ∧
    dist (point L ℓ N i) (point L ℓ N j) ≤ 2*(R*size m ℓ N (L.level i))/3

def past (R : ℕ) (mask : Issue L n → Prop) (p : Issue L n) :=
  univ.filter fun j => source j ∈ group L (source p) R ∧ rankOf R mask j < rankOf R mask p

def dossier (d : ℕ) (mask : Issue L n → Prop) (u : Query L n ℓ N v R o) : Spot L n where
  home := u.val
  mothers := group L (source u.val) R
  past := past R mask u.val
  middle := middle L ℓ N R d (source u.val)
  tree := forest L (source u.val) R
  raw := patch L ℓ (source u.val) R
  root := group_self ..
  contains := forest_contains _ _ _
  lower := filter_subset _ _
  previous _ h := (mem_filter.mp h).2.1
  close := by
    rintro (p|z) hi j hj
    · exact (notMem_empty _ hj).elim
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact forest_closed L _ R z hi a
  entry _ hi _ hj he := forest_entry g.separate hi hj he
  margin := g.margin u.property

theorem fits (u : Query L n ℓ N v R o) : (g.dossier d mask u).Fits σ where
  below := by
    rintro (p|z) hj
    · change σ p ⊆ _
      rw [g.pins_eq u.property hj]
      exact forest_pixels g.regular hj
    exact empty_subset _
  above := by
    rintro (p|z) x hx he
    · obtain ⟨j,hj,hu⟩ := mem_patch.mp he
      obtain ⟨i,hi,hb,hx'⟩ := descend_to g.regular hu (Nat.zero_le _)
      have hf := mem_forest.mpr ⟨j,hj,hb⟩
      rcases i with q|y
      · have hq := g.pins_eq u.property hf
        rw [← hq] at hx'
        exact (g.disjoint p q x hx hx').symm ▸ hf
      exact (Nat.succ_ne_zero _ hi).elim
    exact (notMem_empty _ hx).elim

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

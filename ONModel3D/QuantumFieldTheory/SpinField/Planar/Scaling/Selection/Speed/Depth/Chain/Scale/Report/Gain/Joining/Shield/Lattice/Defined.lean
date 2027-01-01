module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical chart hypotheses follow from one box of top mothers
and the exact spin tiling on the expanded leaf box. -/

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
variable {mask : Issue L n → Prop} {u : Query L n ℓ N v R o}
    {g : Scene L ℓ N v R o σ}

theorem cube_zero (hm : 0 < m)
    (hx : dist o (loc m ℓ N x) ≤ reach v R) :
    index 0 ℓ x ∈ box (Experiment.reach m N (cube o v R)) := by
  have h := locate (m := m) (ℓ := ℓ) (N := N) x 0
  have hu : size m ℓ N 0 ≤ 1 :=
    ((size_strict hm).monotone (Nat.zero_le _)).trans_eq (size_self ..)
  have hv := cube_mem (m := m) (ℓ := ℓ) (N := N) (o := o) (v := v) (R := R)
    (Nat.zero_le N) ((dist_triangle _ _ _).trans ((add_le_add hx h.le).trans
      (add_le_add le_rfl (by linarith only [hu] : size m ℓ N 0/2 ≤ 1))))
  exact hv

theorem inhabited_scene (hm : 0 < m) (hR : 100 ≤ R)
    (hr : Regular L) (hs : L.Separate)
    (ht : ∀ z ∈ box (cube o v R), (h,z) ∈ L.nodes)
    (hb : box (combine (combine (Experiment.reach m h (cube o v R)) m) ℓ) ⊆ L.region)
    (ha : ∀ z : ↥L.leaf, z.val ∈ box (Experiment.reach m h (cube o v R)) →
      ∀ d, σ (z,d) = tile 0 ℓ (child m z.val d))
    (hp : ∀ p q x, x ∈ σ p → x ∈ σ q → p = q) :
    Scene L ℓ (h+1) v R o σ where
  regular := hr
  covers x hx := by
    let z := index 0 (Layout.radius m ℓ (h+1)) x
    exact ⟨.inr ⟨(h,z),ht z (cube_root hx)⟩,rfl,index_mem ..⟩
  separate := hs
  big := hR
  positive := hm
  inside x hx := by
    apply hb
    rw [← index_iff,← Layout.reach_succ]
    exact cube_zero hm hx
  reads p h₁ := ha p.1 (cube_parent h₁) p.2
  disjoint := hp

def pixelSite (h₀ : box (Experiment.reach m h C) ⊆ L.leaf)
    (x : ↥(box (Experiment.reach m (h+1) C))) : Pixel L :=
  (⟨index 0 m x.val,h₀ (index_iff.mpr (by rw [← Layout.reach_succ]; exact x.property))⟩,
    offset m x.val)

theorem pixelSite_slot (h₀ : box (Experiment.reach m h C) ⊆ L.leaf)
    (x : ↥(box (Experiment.reach m (h+1) C))) :
    L.slot (.inl (pixelSite h₀ x)) = x.val :=
  add_sub_cancel _ _

theorem pixelSite_inj (h₀ : box (Experiment.reach m h C) ⊆ L.leaf) :
    Function.Injective (pixelSite h₀) := by
  intro x y h
  apply Subtype.ext
  rw [← pixelSite_slot h₀ x,← pixelSite_slot h₀ y,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end

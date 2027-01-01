module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Cover

/-! A padded collection at the next layer covers every required parent site, and the previous collars cost nothing additional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

variable {s t : Finset Cell} {h : ℕ} {W : Finset Site} {a b : Cell} {x : Site}

variable {m : ℕ}

structure Covering (m h : ℕ) (s : Finset Cell) (W : Finset Site) (t : Finset Cell) : Prop where
  thick : Cluster.thick h t
  clear : Cluster.clear h t
  covers : (rings h s).image (Block.index 0 m) ∪ W ⊆ cover t
  touches : Cluster.touches t ((rings h s).image (Block.index 0 m) ∪ W)
  budget : cost h t ≤ cost h s + W.card*(h+h)

theorem layer (hm : 1 ≤ m) (hs : thick h s) (W : Finset Site) :
    ∃ t, Covering m h s W t := by
  obtain ⟨t,ht,hth,hc,ht',hb⟩ := select h (thick_add hs m W) (cover_add hm hs W)
  exact ⟨t,hth,ht,hc,ht',hb.trans (cost_add m h s W)⟩

def build (h : ℕ) (hm : 1 ≤ m) (V : ℕ → Finset Site) : ℕ → {s : Finset Cell // thick h s}
  | 0 => ⟨∅,fun _ ha => False.elim (notMem_empty _ ha)⟩
  | n+1 =>
    let v := build h hm V n
    let d := layer hm v.property ((V n).image (Block.index 0 m))
    ⟨d.choose,d.choose_spec.thick⟩

variable (h : ℕ) (hm : 1 ≤ m) (V : ℕ → Finset Site)

def panel (n : ℕ) := (build h hm V n).val

theorem step (n : ℕ) :
    Covering m h (panel h hm V n) ((V n).image (Block.index 0 m)) (panel h hm V (n+1)) := by
  unfold panel
  rw [build]
  exact (layer hm (build h hm V n).property ((V n).image (Block.index 0 m))).choose_spec

theorem total (n : ℕ) : cost h (panel h hm V n) ≤ (∑ i ∈ range n, (V i).card)*(h+h) := by
  induction n with
  | zero => simp [panel,build,cost]
  | succ n ih =>
    rw [sum_range_succ,add_mul]
    exact (step h hm V n).budget.trans (Nat.add_le_add ih
      (Nat.mul_le_mul_right _ card_image_le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end

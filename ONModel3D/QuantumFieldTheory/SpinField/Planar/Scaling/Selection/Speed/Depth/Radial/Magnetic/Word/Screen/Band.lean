module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Gap

/-! Allow a thick cluster of arbitrary radius. Only the collar width is charged in the exponential separation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Magnetic.Word.Cross (nearPatch farPatch)
open Critical StatisticalMechanics
open scoped Classical

structure Band where
  radius : ℕ
  depth : ℕ

namespace Band

variable {k D R : ℕ} {L : Band} {z : Site}

def total (L : Band) := L.radius + L.depth
def gap (k : ℕ) (L : Band) := Cross.gap k L.depth
def low (L : Band) (i : Fin (k+1)) := L.radius + Cross.low L.depth i
def high (L : Band) (i : Fin (k+1)) := L.radius + Cross.high L.depth i

theorem high_le (L : Band) (i : Fin (k+1)) : high L i ≤ total L :=
  Nat.add_le_add_left (Cross.high_le L.depth i) _

theorem ordered {i j : Fin (k+1)} (h : i < j) :
    high L i + gap k L ≤ low L j := by
  rw [high,add_assoc]
  exact Nat.add_le_add_left (Cross.ordered h) _

def meets (D : ℕ) (z : Site) (R : ℕ) (L : Band) (u : Site) (i : Fin (k+1)) :=
  ¬ nearPatch D z (combine (low L i) R) u ∧ ¬ farPatch D z (combine (high L i) R) u

theorem earlier (h : 2 * Nat.sqrt D ≤ gap k L * width R) {i j : Fin (k+1)} (hij : i < j)
    {u : Site} (hi : meets D z R L u i) : nearPatch D z (combine (low L j) R) u := by
  obtain ⟨w,hw,hw'⟩ := show ∃ w ∈ StatisticalMechanics.move u (box (Nat.sqrt D)), w-z ∈ box (combine (high L i) R) by
    simpa only [farPatch,not_forall,not_not,exists_prop] using hi.2
  intro y hy
  have h₁ : ‖y-w‖ ≤ Nat.sqrt D + (Nat.sqrt D:ℝ) :=
    (norm_sub_le_norm_sub_add_norm_sub y u w).trans
      (add_le_add ((mem_move_box ..).mp hy) ((norm_sub_rev ..).trans_le ((mem_move_box ..).mp hw)))
  have h₂ : 2 * Nat.sqrt D + combine (high L i) R ≤ combine (low L j) R := by
    have ht := Nat.mul_le_mul_right (width R) (ordered (L := L) hij)
    rw [add_mul] at ht
    unfold combine
    omega
  apply mem_box_norm.mpr
  refine (norm_sub_le_norm_sub_add_norm_sub y w z).trans
    ((add_le_add h₁ (mem_box_norm.mp hw')).trans ?_)
  rw [← Nat.cast_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

theorem unique (h : 2 * Nat.sqrt D ≤ gap k L * width R) {i j : Fin (k+1)} {u : Site}
    (hi : meets D z R L u i) (hj : meets D z R L u j) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim (hj.1 (earlier h he hi))
  · exact he
  exact False.elim (hi.1 (earlier h he hj))

def tag (k D : ℕ) (z : Site) (R : ℕ) (L : Band) (u : Site) : Option (Fin (k+1)) :=
  if he : ∃ i : Fin (k+1), meets D z R L u i then some he.choose else none

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry

/-! Place one more gap than the requested coefficient order.
Its coarse width controls screening, while its fine width ensures
that every interaction patch can meet at most one such gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Critical StatisticalMechanics Finset
open scoped Classical

variable {D k L r : ℕ} {z : Site}

theorem mem_kept {I : Type} {u : Site} {tag : Site → Option I} {S : Finset I} :
    u ∈ kept D tag S ↔ u ∈ box D ∧ tag u ∈ S.insertNone := mem_filter

def gap (k L : ℕ) := L / (4*(k+1))

def low (L : ℕ) (i : Fin (k+1)) := L/2 + (2*i.val) * gap k L
def high (L : ℕ) (i : Fin (k+1)) := low L i + gap k L

theorem low_le (L : ℕ) (i : Fin (k+1)) : L/2 ≤ low L i := Nat.le_add_right ..

theorem high_le (L : ℕ) (i : Fin (k+1)) : high L i ≤ L := by
  have he : (4*(k+1))*gap k L ≤ L := Nat.mul_div_le ..
  have hh := Nat.mul_le_mul_right (gap k L) (show 2*(2*i.val+1) ≤ 4*(k+1) by omega)
  rw [Nat.mul_assoc,add_mul,one_mul] at hh
  unfold high low
  omega

theorem ordered {i j : Fin (k+1)} (h : i < j) :
    high L i + gap k L ≤ low L j := by
  have hh := Nat.mul_le_mul_right (gap k L) (show 2*i.val+2 ≤ 2*j.val by omega)
  rw [add_mul] at hh
  unfold high low
  omega

def nearPatch (D : ℕ) (z : Site) (a : ℕ) (u : Site) :=
  ∀ y ∈ move u (box (Nat.sqrt D)), y-z ∈ box a

def farPatch (D : ℕ) (z : Site) (a : ℕ) (u : Site) :=
  ∀ y ∈ move u (box (Nat.sqrt D)), y-z ∉ box a

def meets (D : ℕ) (z : Site) (r L : ℕ) (u : Site) (i : Fin (k+1)) :=
  ¬ nearPatch D z (combine (low L i) r) u ∧ ¬ farPatch D z (combine (high L i) r) u

theorem earlier (h : 2 * Nat.sqrt D ≤ gap k L * width r) {i j : Fin (k+1)} (hij : i < j)
    {u : Site} (hi : meets D z r L u i) : nearPatch D z (combine (low L j) r) u := by
  obtain ⟨w,hw,hw'⟩ := show ∃ w ∈ move u (box (Nat.sqrt D)), w-z ∈ box (combine (high L i) r) by
    simpa only [farPatch,not_forall,not_not,exists_prop] using hi.2
  intro y hy
  have h₁ : ‖y-w‖ ≤ Nat.sqrt D + (Nat.sqrt D:ℝ) :=
    (norm_sub_le_norm_sub_add_norm_sub y u w).trans
      (add_le_add ((mem_move_box ..).mp hy) ((norm_sub_rev ..).trans_le ((mem_move_box ..).mp hw)))
  have h₂ : 2 * Nat.sqrt D + combine (high L i) r ≤ combine (low L j) r := by
    have ht := Nat.mul_le_mul_right (width r) (ordered (L := L) hij)
    rw [add_mul] at ht
    unfold combine
    omega
  apply mem_box_norm.mpr
  refine (norm_sub_le_norm_sub_add_norm_sub y w z).trans
    ((add_le_add h₁ (mem_box_norm.mp hw')).trans ?_)
  rw [← Nat.cast_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

theorem unique (h : 2 * Nat.sqrt D ≤ gap k L * width r) {i j : Fin (k+1)} {u : Site}
    (hi : meets D z r L u i) (hj : meets D z r L u j) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim (hj.1 (earlier h he hi))
  · exact he
  exact False.elim (hi.1 (earlier h he hj))

def tag (k D : ℕ) (z : Site) (r L : ℕ) (u : Site) : Option (Fin (k+1)) :=
  if he : ∃ i : Fin (k+1), meets D z r L u i then some he.choose else none

theorem absent (h : 2 * Nat.sqrt D ≤ gap k L * width r) {i : Fin (k+1)}
    {J : Finset (Fin (k+1))} (hi : i ∉ J) {u : Site}
    (hu : u ∈ kept D (tag k D z r L) J) :
    nearPatch D z (combine (low L i) r) u ∨ farPatch D z (combine (high L i) r) u := by
  by_contra! hn
  have he : ∃ i : Fin (k+1), meets D z r L u i := ⟨i,hn⟩
  have hh := (mem_kept.mp hu).2
  have ht : tag k D z r L u = some i := by
    rw [tag,dite_eq_left he,unique h he.choose_spec hn]
  rw [ht] at hh
  exact hi (some_mem_insertNone.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end

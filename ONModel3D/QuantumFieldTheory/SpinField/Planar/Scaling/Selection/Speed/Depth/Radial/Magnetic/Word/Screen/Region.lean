module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Band

/-! Assign each potential to at most one gap using the actual local support radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Critical Reference PowerSeries Finset WordJet
open Magnetic.Word.Survey (Sheet LocalDensity)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {q : Letters A}
    {N k r : ℕ} {K : ℝ} {W : Sheet N A → Direction}
    {P : ↥(box N) → Sheet N A → Direction}

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Band (gap low high)
open StatisticalMechanics
variable {z : Site} {R : ℕ} {L : Band}

structure Room (N k r : ℕ) (z : Site) (R : ℕ) (L : Band) : Prop where
  inside : ‖z‖ + combine L.total R ≤ ((N/2:ℕ):ℝ)
  size : 2*r ≤ gap k L * width R

def assign (k r : ℕ) (z : Site) (R : ℕ) (L : Band) : Option ↥(box N) → Option (Fin (k+1))
  | none => none
  | some u => Band.tag k (r*r) z R L u.val

def support (N r : ℕ) : Option ↥(box N) → ↥(box (4*N)) → Prop
  | none, y => y.val ∉ box (N/2)
  | some u, y => y.val - u.val ∈ box r

theorem respects (h : LocalDensity q k N r K W P) (u : Option ↥(box N))
    {x y : Sheet N A} (he : ∀ j, support N r u j → x j = y j) :
    term W P u x = term W P u y := by
  cases u with
  | none => exact congrArg logarithm (h.outside x y he)
  | some u => exact h.inside u x y he

theorem Room.beyond (h : Room N k r z R L) (i : Fin (k+1))
    {x : Site} (hx : x ∉ box (N/2)) :
    x-z ∉ box (combine (high L i) R) := by
  intro he
  apply hx
  rw [mem_box_norm]
  have ht : combine (high L i) R ≤ combine L.total R :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Band.high_le L i)) _
  exact (norm_le_norm_sub_add x z).trans
    ((add_le_add ((mem_box_norm.mp he).trans (Nat.cast_le.mpr ht)) le_rfl).trans
      ((add_comm ..).le.trans h.inside))

theorem Room.side (h : Room N k r z R L) (i : Fin (k+1))
    (u : Option ↥(box N)) (hu : assign k r z R L u ≠ some i) :
    (∀ j, support N r u j → j.val-z ∈ box (combine (low L i) R)) ∨
    (∀ j, support N r u j → j.val-z ∉ box (combine (high L i) R)) := by
  cases u with
  | none => exact Or.inr fun _ hj => h.beyond i hj
  | some u =>
    have hr : Nat.sqrt (r*r) = r := by
      have h₁ := Nat.sqrt_le' (r*r)
      exact le_antisymm (by nlinarith) (Nat.le_sqrt.mpr le_rfl)
    have hf : 2 * Nat.sqrt (r*r) ≤ gap k L * width R := by
      rw [hr]
      exact h.size
    have hs (j : ↥(box (4*N))) (hj : support N r (some u) j) :
        j.val ∈ StatisticalMechanics.move u.val (box (Nat.sqrt (r*r))) := by
      rw [hr,mem_move_box]
      exact mem_box_norm.mp hj
    have hh : ¬ Band.meets (r*r) z R L u.val i := by
      intro hg
      have he : ∃ j : Fin (k+1), Band.meets (r*r) z R L u.val j := ⟨i,hg⟩
      apply hu
      rw [assign,Band.tag,dite_eq_left he,Band.unique hf he.choose_spec hg]
    by_cases hn : Cross.nearPatch (r*r) z (combine (low L i) R) u.val
    · exact Or.inl fun j hj => hn _ (hs j hj)
    have hg : Cross.farPatch (r*r) z (combine (high L i) R) u.val :=
      Classical.byContradiction fun hc => hh ⟨hn,hc⟩
    exact Or.inr fun j hj => hg _ (hs j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Positive

/-! Read the neutral-group comparison on the magnetic table, then
express the two Boolean labels by the corresponding lists of windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open NonGaussian
open Replica.Free (Dose)
open Collision.Ring (spinUnit spinUnit_pos)

namespace Cloud

theorem table_perm (ν : State) (z : UnitFn) (v : ℕ) {P Q N M : List Dose}
    (hp : P.Perm Q) (hn : N.Perm M) : table ν z v P N = table ν z v Q M := by
  simp only [table, Stable.scaled, (hp.map (fun _ => spinUnit z v)).prod_eq,
    (hn.map (fun _ => spinUnit z v)).prod_eq, lattice_perm ν hp hn]

theorem table_group {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (v : ℕ)
    {P N A B : List Dose} (hp : Pos P) (hn : Pos N) (ha : Pos A) (hb : Pos B)
    (he : A.length = B.length) : Group.Word.Bound (table ν z v) P N A B := by
  have hg := Group.Word.positive hν (smear_all hp) (smear_all hn) (smear_all ha)
    (smear_all hb) (by simpa only [List.length_map] using he)
  have hl : Group.Word.Bound (lattice ν) P N A B := Group.Word.Bound.pull smear hg
  exact hl.scale _ (fun _ => (spinUnit_pos z v).le)

end Cloud

namespace Descent

theorem map_labels_row {I : Type} (x y : I) (m n : ℕ) :
    (row m n).map (labels x y) = List.replicate m x ++ List.replicate n y := by
  rw [row, List.map_append, List.map_replicate, List.map_replicate]
  rfl

theorem entry_sideTable (ν : State) (z : UnitFn) (v : ℕ) (x h y g : Dose) (i j k l : ℕ) :
    entry (sideTable ν z v x h y g) i j k l =
      (Cloud.table ν z v (List.replicate i x ++ List.replicate j g)
        (List.replicate k y ++ List.replicate l h)).re := by
  simp only [entry, sideTable, map_labels_row]

end Descent
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

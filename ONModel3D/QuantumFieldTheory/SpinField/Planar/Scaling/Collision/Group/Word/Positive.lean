module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Positive.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Site

/-! Extend the two neutral-group estimates from spins to positive
finite linear combinations. Equal length is required only in the
second group and is preserved by every substitution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Removal NonGaussian

variable {ν : State}

private theorem spin_bound (hν : IsFreeBoundaryState betaChi ν) (p n a b : List Site)
    (he : a.length = b.length) :
    Bound (value ν) (p.map spin) (n.map spin) (a.map spin) (b.map spin) := by
  have hpair (i j : Site) : value ν [spin i] [spin j] = siteMoment ν [i] [j] :=
    value_spin ν [i] [j]
  have h := site hν p n a b he
  constructor
  · simpa only [loss, mark_map, ← List.map_append, value_spin, hpair] using h.upper
  · simpa only [loss, mark_map, ← List.map_append, value_spin, hpair] using h.lower

theorem positive (hν : IsFreeBoundaryState betaChi ν) {p n a b : List Test}
    (hp : All p) (hn : All n) (ha : All a) (hb : All b) (he : a.length = b.length) :
    Bound (value ν) p n a b := by
  refine extend (fun l => Bound (value ν) l n a b) (fun P => ?_)
    (fun _ _ _ _ _ _ => Bound.mix_first_pos) hp
  refine extend (fun l => Bound (value ν) (P.map spin) l a b) (fun N => ?_)
    (fun _ _ _ _ _ _ => Bound.mix_first_neg) hn
  refine extend (fun l => l.length = b.length → Bound (value ν) (P.map spin) (N.map spin) l b)
    (fun A => ?_) ?_ ha he
  · refine extend (fun l => (A.map spin).length = l.length →
      Bound (value ν) (P.map spin) (N.map spin) (A.map spin) l) (fun B h => ?_) ?_ hb
    · exact spin_bound hν P N A B (by simpa only [List.length_map] using h)
    · intro s t u v r q hr hq hu hv h
      apply Bound.mix_second_neg hr hq
      · exact hu (by simpa only [List.length_append, List.length_cons] using h)
      · exact hv (by simpa only [List.length_append, List.length_cons] using h)
  · intro s t u v r q hr hq hu hv h
    apply Bound.mix_second_pos hr hq
    · exact hu (by simpa only [List.length_append, List.length_cons] using h)
    · exact hv (by simpa only [List.length_append, List.length_cons] using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

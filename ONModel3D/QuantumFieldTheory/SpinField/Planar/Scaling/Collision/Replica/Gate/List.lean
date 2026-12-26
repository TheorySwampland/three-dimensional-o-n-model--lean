module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition

/-! Packing a list on the first sheet adds its counts there and
leaves both conjugated lists unchanged. The exterior access conditions
then apply directly to every occurrence of a possible partner. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge
open Collision.Group (total)

variable {I E : Type}

theorem tags_true_pack (P : List (Bool × I)) (X : List I) :
    tags true (P ++ pack X) = tags true P ++ X := by
  simp [tags, pack, List.filter_map, Function.comp_def]

theorem tags_false_pack (P : List (Bool × I)) (X : List I) :
    tags false (P ++ pack X) = tags false P := by
  simp [tags, pack, List.filter_map, Function.comp_def]

variable [DecidableEq I]

def counts (X : List I) : I → ℕ := fun i => X.count i

@[simp] theorem counts_nil : counts ([] : List I) = 0 := by
  funext i
  simp [counts]

theorem counts_append (X Y : List I) : counts (X ++ Y) = counts X + counts Y :=
  funext fun _ => List.count_append

theorem mem_of_counts_ne {X : List I} {i : I} (hi : counts X i ≠ 0) : i ∈ X :=
  List.count_pos_iff.mp (Nat.pos_of_ne_zero hi)

theorem mem_of_counts_tags_ne {P : List (Bool × I)} {b : Bool} {i : I}
    (hi : counts (tags b P) i ≠ 0) : (b, i) ∈ P := by
  obtain ⟨⟨l, j⟩, hj, rfl⟩ := List.mem_map.mp (mem_of_counts_ne hi)
  obtain ⟨hp, he⟩ := List.mem_filter.mp hj
  have hb : l = b := beq_iff_eq.mp he
  subst l
  exact hp

variable [Fintype I]

theorem total_counts (X : List I) : total (counts X) = X.length := by
  simpa only [counts, total, Multiset.coe_count, Multiset.coe_card] using
    (Multiset.sum_count_eq_card (m := (X : Multiset I)) (fun i _ => Finset.mem_univ i))

variable [Fintype E]

theorem physical_pack (g : Graph I E) (v : I → ℝ) (P N : List (Bool × I)) (X Y : List I) :
    physical g v (P ++ pack X) (N ++ pack Y) =
      counted g v (counts (tags true P) + counts X) (counts (tags true N) + counts Y)
        (counts (tags false N)) (counts (tags false P)) := by
  rw [physical_counted, tags_true_pack, tags_true_pack, tags_false_pack, tags_false_pack,
    ← counts_append, ← counts_append]
  rfl

variable {g : Graph I E} {v a b : I → ℝ} {S : I → I → Prop} {J : I → I → ℝ}
    {d : ℕ} {r A B L : ℝ} {P N : List (Bool × I)} {X Y : List I}

theorem Access.room (hA : Access (response g 1) |v| a b S d r A B P N X Y)
    (h : Chain.Schedule g |v| 0 a b L 0 S)
    (hJ : Screen g |v| 0 (abs_nonneg v) le_rfl J) :
    Room g |v| (h.scale.units J) d r A B (counts (tags true P)) (counts (tags true N))
      (counts (tags false N)) (counts (tags false P)) (counts X) (counts Y) where
  hr := hA.hr
  hA := hA.hA
  hB := hA.hB
  fits := by
    have ha : Chain.Allowed (|v| + |(0 : I → ℝ)|) S (P ++ pack X) (N ++ pack Y) := by
      simpa only [abs_zero, add_zero] using hA.allowed
    have hp : (P ++ pack X).length ≤ d := by simpa only [pack, List.length_append,
      List.length_map] using hA.lenP
    have hn : (N ++ pack Y).length ≤ d := by simpa only [pack, List.length_append,
      List.length_map] using hA.lenN
    have he := ha.external hp hn
    rw [abs_zero, tags_true_pack, tags_true_pack, tags_false_pack, tags_false_pack] at he
    rw [← counts_append, ← counts_append]
    exact h.fits hJ he
  plus i hi := hA.plus i (mem_of_counts_ne hi)
  minus j hj := hA.minus j (mem_of_counts_ne hj)
  edge i j hi hj := by
    have hy := mem_of_counts_ne hj
    rcases hi with hi | hi
    · exact hA.leg (true, i) (mem_of_counts_tags_ne hi) rfl j hy
    · exact hA.field i hi j hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

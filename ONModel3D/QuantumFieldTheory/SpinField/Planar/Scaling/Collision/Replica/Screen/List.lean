module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Bound

/-! Convert physical lists to counts in the two sheets. The second
sheet carries the conjugate orientation. It exchanges the two lists
in the count table while preserving the physical endpoint weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type}

section Count

variable [DecidableEq I]

private abbrev tally (b : Bool) (P : List (Bool × I)) := fun i => (tags b P).count i

private theorem tally_cons (b l : Bool) (i : I) (P : List (Bool × I)) :
    tally b ((l,i)::P) = if l = b then tally b P + Pi.single i 1 else tally b P := by
  funext j
  by_cases h : l = b
  · subst l
    by_cases hji : j = i
    · subst j
      simp [tally, tags]
    · simp [tally, tags, hji, Ne.symm hji]
  · simp [tally, tags, h]

private theorem tally_mem {b : Bool} {P : List (Bool × I)} {i : I}
    (hi : tally b P i ≠ 0) : (b,i) ∈ P := by
  have hm : i ∈ tags b P := List.count_pos_iff.mp (Nat.pos_of_ne_zero hi)
  obtain ⟨⟨l,j⟩, hx, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hx, hh⟩ := List.mem_filter.mp hx
  have hl : l = b := beq_iff_eq.mp hh
  subst l
  exact hx

variable [Fintype I]

private theorem total_tags (P : List (Bool × I)) :
    Group.total (tally true P) + Group.total (tally false P) = P.length := by
  induction P with
  | nil => simp [tally, tags, Group.total]
  | cons x P ih =>
    rcases x with ⟨(_|_),i⟩ <;>
      simp [tally_cons, Group.total_add] <;> omega

private theorem prod_tags (a : I → ℝ) (P : List (Bool × I)) :
    (P.map fun i => a i.2).prod =
      Weight.prod a (tally true P) * Weight.prod a (tally false P) := by
  induction P with
  | nil => simp [tally, tags, Weight.prod]
  | cons x P ih =>
    rcases x with ⟨(_|_),i⟩ <;>
      simp [tally_cons, Weight.prod_add, ih] <;> ac_rfl

theorem load_eq (a b : I → ℝ) (P N : List (Bool × I)) :
    Probe.load a b P N =
      Weight.prod a (fun i => (tags true P).count i) *
      Weight.prod b (fun i => (tags true N).count i) *
      Weight.prod b (fun i => (tags false N).count i) *
      Weight.prod a (fun i => (tags false P).count i) := by
  rw [Probe.load, prod_tags, prod_tags]
  unfold tally
  ac_rfl

theorem Allowed.external {v w : I → ℝ} {S : I → I → Prop} {P N : List (Bool × I)}
    (he : Allowed (|v|+|w|) S P N) {d : ℕ} (hp : P.length ≤ d) (hn : N.length ≤ d) :
    External |v| |w| S d (fun i => (tags true P).count i) (fun i => (tags true N).count i)
      (fun i => (tags false N).count i) (fun i => (tags false P).count i) := by
  have hne (i) (hi : |v| i ≠ 0 ∨ |w| i ≠ 0) : (|v| + |w|) i ≠ 0 := by
    rcases hi with h | h
    · exact ((lt_of_le_of_ne (abs_nonneg v i) h.symm).trans_le
        (le_add_of_nonneg_right (abs_nonneg w i))).ne'
    · exact ((lt_of_le_of_ne (abs_nonneg w i) h.symm).trans_le
        (le_add_of_nonneg_left (abs_nonneg v i))).ne'
  refine ⟨(total_tags P).le.trans hp, (total_tags N).le.trans hn, ?_, ?_, ?_⟩
  · rintro i j (⟨hi,hj⟩ | ⟨hi,hj⟩) <;>
      exact he.plain _ (tally_mem hi) _ (tally_mem hj) rfl
  · rintro i j (hi | hi) hj <;> exact he.source _ (tally_mem hi) j (hne j hj)
  · rintro i j hi (hj | hj) <;> exact he.target _ (tally_mem hj) i (hne i hi)

theorem linear_eq [Fintype E] (g : Graph I E) (v w : I → ℝ) (P N : List (Bool × I)) :
    linear g v w P N = Truncate.first g v w
      (fun i => (tags true P).count i) (fun i => (tags true N).count i)
      (fun i => (tags false N).count i) (fun i => (tags false P).count i) := by
  have h (U V : List (Bool × I)) : physical g v U V =
      counted g v (tally true U) (tally true V) (tally false V) (tally false U) :=
    physical_counted g v U V
  simp [linear, h, tally_cons, Truncate.first]

end Count

theorem Schedule.physical [Fintype I] [Fintype E] {g : Graph I E}
    {v w a b : I → ℝ} {L u : ℝ} {S : I → I → Prop} {P N : List (Bool × I)}
    (h : Schedule g |v| |w| a b L u S) (he : Allowed (|v|+|w|) S P N)
    {d : ℕ} (hp : P.length ≤ d) (hn : N.length ≤ d) :
    |Replica.physical g (v+w) P N - mass g w * linear g v w P N| ≤
      mass g (|v|+|w|) * price d (3*L) * (3*u)^2 * Probe.load a b P N := by
  classical
  rw [physical_counted, linear_eq, load_eq]
  exact h.truncate (he.external hp hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Matrix

/-! The operator bound for fixed diameter, retained labels, and outer shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {R n k : ℕ} {b ρ : ℝ}
  {D T U : Finset ι} {z : ι → Site} {d : ι → ℕ} {f : (ι → Site) → ℝ}

open Table.Partition

open scoped Classical in
def part (R k : ℕ) (D T U : Finset ι) (d : ι → ℕ) (z : ι → Site) (f : (ι → Site) → ℝ)
    (x : ι → Site) : ℝ :=
  if End D d z f x T U ∧ Slice R k (shifted x z U) then |mixed D f x z| else 0

omit [Fintype ι] in
theorem part_nonneg (x : ι → Site) : 0 ≤ part R k D T U d z f x := by
  unfold part; split <;> simp

omit [Fintype ι] in
theorem part_ne {x : ι → Site} (hx : part R k D T U d z f x ≠ 0) :
    End D d z f x T U ∧ Slice R k (shifted x z U) := by
  unfold part at hx
  split at hx
  · assumption
  contradiction

theorem Data.part_bound (h : Data n R b ρ D d z f) (S : Finset Site)
    (s : ι → Prop) [DecidablePred s] (a : {i // s i}) (l : {i // ¬s i}) :
    Bound (table s S (part R k D T U d z f))
      (√125 * allot n (Fintype.card ι) (2^k) R D d) := by
  let anchor (v : Site) := Cumulant.Count.cell (8*R) k (v + move z U a)
  let near (v : Site) := around (8*R) k (v + move z U l)
  have ha (x) (hx : part R k D T U d z f x ≠ 0) : anchor (x a) ∈ near (x l) := by
    have hc := (part_ne hx).2.neighbor h.radius a l
    rw [shifted_eq_add] at hc
    exact hc
  have hb := table_block s S _ a l anchor near ha (m := 125) (fun _ => (card_around _ _ _).le)
    (c := allot n (Fintype.card ι) (2^k) R D d) (allot_nonneg (by positivity) (by positivity))
  suffices Bound (table s S (part R k D T U d z f))
      (√((125:ℕ):ℝ) * allot n (Fintype.card ι) (2^k) R D d) by simpa using this
  refine hb fun g X hx => ?_
  refine le_trans ?_ (h.block a (fun x h => (part_ne (hx x h).2).1)
    (fun x h => (part_ne (hx x h).2).2) (g := g) fun x h => by
      rw [shifted_eq_add]; exact (hx x h).1)
  exact sum_le_sum fun x hx' => by
    rw [part,ite_eq_left (part_ne (hx x hx').2),sq_abs]

omit [DecidableEq ι] [Fintype ι] in
/-- The initial diameter is uniform in the height of the plane. -/
theorem front_narrow {x : ι → Site} {p : ℤ} (hx : ∀ i, x i ∈ front₀ p 0 R R) :
    Narrow (2*R) x := by
  intro i j c
  have h₁ := mem_front₀.mp (hx i)
  have h₂ := mem_front₀.mp (hx j)
  have ht : |x i c - x j c| ≤ 2*(2*(R:ℤ)) := by
    simp only [abs_le] at h₁ h₂ ⊢
    rcases show c = 0 ∨ c = 1 ∨ c = 2 by omega with rfl|rfl|rfl <;> omega
  exact_mod_cast ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end

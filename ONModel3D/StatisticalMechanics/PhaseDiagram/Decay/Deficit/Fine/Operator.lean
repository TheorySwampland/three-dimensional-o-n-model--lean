module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Total

/-! Full-box operator norm for arbitrary fixed even differences, slow/fine.md (2)
before applying the outer row kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {R n k : ℕ} {b ρ : ℝ}
  {D T U : Finset ι} {z : ι → Site} {d : ι → ℕ} {f : (ι → Site) → ℝ}

open Table.Partition

variable {s : ι → Prop} [DecidablePred s] {S : Finset Site}
  {A M : (ι → Site) → ℝ} {B C : ℝ}

theorem dominate_table (h : Bound (table s S M) C) (hb : 0 ≤ B)
    (hA : ∀ x : ι → Site, (∀ i, x i ∈ S) → |A x| ≤ B * M x) :
    Bound (table s S A) (B*C) := by
  refine dominated h hb fun u v =>
    hA (fun i => (if hi : s i then u ⟨i,hi⟩ else v ⟨i,hi⟩).val) fun i => Subtype.property _

theorem Data.absolute (h : Data n R b ρ D d z f) (p : ℤ) (s : ι → Prop) [DecidablePred s]
    (hs : ∃ a, s a) (hl : ∃ l, ¬s l) :
    Bound (table s (front₀ p 0 R R) (fun x => |mixed D f x z|))
      ((n:ℝ)^(3165*Fintype.card ι) * rate D R d (1/32000000)) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨l,hq⟩ := hl
  let M (w : (Finset ι × Finset ι) × ℕ) := part R w.2 D w.1.1 w.1.2 d z f
  let c (w : (Finset ι × Finset ι) × ℕ) :=
    √125 * allot n (Fintype.card ι) (2^w.2) R D d
  have hb (w) (_ : w ∈ parts R D) : Bound (table s (front₀ p 0 R R) (M w)) (c w) :=
    h.part_bound _ _ ⟨a,ha⟩ ⟨l,hq⟩
  have ht : Bound (table s (front₀ p 0 R R) (fun y => ∑ w ∈ parts R D, M w y))
      (∑ w ∈ parts R D, c w) := isCross_bound.sum _ hb
  refine (dominate_table ht zero_le_one ?_).mono ?_
  · intro x hx
    rw [abs_abs,one_mul]
    exact cover_parts (front_narrow hx) (fun i hi => (h.side i hi).2)
      (fun i hi u => (h.step i hi u).2)
  rw [one_mul]
  exact total_price h.budget.base (by linarith [h.order])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end

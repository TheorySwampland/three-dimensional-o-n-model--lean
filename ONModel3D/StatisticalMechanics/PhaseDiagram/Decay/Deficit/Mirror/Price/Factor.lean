module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Kernel

/-! A positive factor for a single side of each cumulant block. A narrow one-sided block
is paid for by its actual cumulant at the last diameter, not by the wide price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open MeasureTheory
open Cumulant.Count (kernel Narrow fullPrice)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C A : Finset ι} {x : ι → Site}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L Y : ℝ} {n : ℕ}

/-- Which positions in a subfamily are coarse. -/
def coarse (C A : Finset ι) : Finset ↥A := univ.filter (fun i => i.1 ∈ C)

omit [Fintype ι] in
theorem mem_coarse {a : ↥A} : a ∈ coarse C A ↔ a.1 ∈ C := by simp [coarse]

open scoped Classical in
/-- The narrow contribution is only used with a coarse coordinate available. -/
def short (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℝ)
    (C : Finset ι) (x : ι → Site) : ℝ :=
  if C.Nonempty ∧ 2 ≤ Fintype.card ι ∧ Narrow L x then |kernel i j ν x| else 0

/-- The two alternatives on one side. -/
def factor (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (L Y : ℝ)
    (C : Finset ι) (x : ι → Site) : ℝ :=
  ((n:ℝ)^3488 * Y)^Fintype.card ι * fullPrice L x + short i j ν L C x

theorem short_nonneg (C : Finset ι) (x : ι → Site) : 0 ≤ short i j ν L C x := by
  unfold short
  split <;> positivity

theorem factor_ge (C : Finset ι) (x : ι → Site) :
    ((n:ℝ)^3488 * Y)^Fintype.card ι * fullPrice L x ≤ factor i j ν n L Y C x :=
  le_add_of_nonneg_right (short_nonneg _ _)

theorem factor_nonneg (hY : 0 ≤ Y) (C : Finset ι) (x : ι → Site) :
    0 ≤ factor i j ν n L Y C x :=
  le_trans (by unfold fullPrice; positivity) (factor_ge C x)

theorem factor_empty (ha : A = ∅) (C : Finset ι) (x : ι → Site) :
    factor i j ν n L Y (coarse C A) (fun a => x a) = 1 := by
  subst A
  have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun a => notMem_empty _ a.2⟩
  simp [factor, price_empty, short]

theorem factor_whole (ha : A = univ) (hd : 2 ≤ Fintype.card ι)
    (hc : C.Nonempty) (hx : Narrow L x) (hY : 0 ≤ Y) :
    |kernel i j ν x| ≤ factor i j ν n L Y (coarse C A) (fun a => x a) := by
  subst A
  let e : ↥(univ : Finset ι) ≃ ι := ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  have hs : (coarse C univ).Nonempty := by
    obtain ⟨a,ha⟩ := hc
    exact ⟨⟨a,mem_univ _⟩,mem_coarse.2 ha⟩
  have hd' : 2 ≤ Fintype.card ↥(univ : Finset ι) := by simpa
  have hn : Narrow L (fun a : ↥(univ : Finset ι) => x a) := fun a b => hx a b
  have : Nonempty (↥(univ : Finset ι)) := Fintype.card_pos_iff.1 (by omega)
  have he : kernel i j ν (fun a : ↥(univ : Finset ι) => x a) = kernel i j ν x :=
    Table.Partition.joint_equiv _ _ e x
  rw [factor, short, ite_eq_left ⟨hs,hd',hn⟩, he]
  exact le_add_of_nonneg_left (by unfold fullPrice; positivity)

theorem factor_both (hY : 0 ≤ Y) (C A : Finset ι) (x : ι → Site) :
    (n:ℝ)^(3488 * Fintype.card ι) * Y^Fintype.card ι *
      (fullPrice L (fun a : ↥A => x a) * fullPrice L (fun a : ↥(Aᶜ) => x a)) ≤
        factor i j ν n L Y (coarse C A) (fun a => x a) *
        factor i j ν n L Y (coarse C Aᶜ) (fun a => x a) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul (factor_ge _ _) (factor_ge _ _)
    (by unfold fullPrice; positivity) (factor_nonneg hY _ _))
  conv_rhs => rw [mul_mul_mul_comm, ← pow_add, Fintype.card_coe, Fintype.card_coe,
    card_add_card_compl, mul_pow, ← pow_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Step

/-! A product estimate for independent signed labels, each occurring in one or two moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

variable {R : Rule ι α} {b r : ℝ}

variable {κ : Type} [DecidableEq κ] {T : Finset κ} {J : κ → Finset ι}
  {X : κ → (ι → α) → ℝ} {H : κ → ℝ} {a c : κ}

variable [DecidableEq α]

/-- The affected moments are either a singleton or a pair with an interpolation rule. -/
def Touch (R : Rule ι α) (T : Finset κ) (J : κ → Finset ι) (i : ι) : Prop :=
  ∃ a ∈ T, i ∈ J a ∧
    ((∀ c ∈ T.erase a, i ∉ J c) ∨
      ∃ c ∈ T.erase a, i ∈ J c ∧ (∀ d ∈ (T.erase a).erase c, i ∉ J d) ∧
        ∃ P, Split R i P)

theorem Bound.next (h : Bound R s z T J) (hi : i ∉ s) (ht : Touch R T J i) :
    Bound R (insert i s) z T J := by
  obtain ⟨a,ha,h₁,h₀ | ⟨c,hc,h₂,h₀,P,hP⟩⟩ := ht
  · rw [← insert_erase ha] at h ⊢
    exact h.single hi (notMem_erase _ _) h₁ h₀
  · have he : a ∉ insert c ((T.erase a).erase c) := by rw [insert_erase hc]; simp
    rw [← insert_erase ha, ← insert_erase hc] at h ⊢
    exact h.shared hi he (notMem_erase _ _) h₁ h₂ h₀ hP

theorem bound (hz : z ∈ Fintype.piFinset R.nodes) (ht : ∀ i ∈ s, Touch R T J i) :
    Bound R s z T J := by
  induction s using Finset.induction_on with
  | empty =>
    intro X H hX
    rw [integral_empty,price,prod_empty,one_mul,abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c hc => (hX c hc).point hz
  | insert i s hi ih =>
    exact (ih fun j hj => ht j (mem_insert_of_mem hj)).next hi (ht i (mem_insert_self _ _))

theorem signed_product (hz : z ∈ Fintype.piFinset R.nodes) (ht : ∀ i, Touch R T J i)
    (hx : ∀ c ∈ T, Probe R univ (J c) (H c) (X c)) :
    |∑ y ∈ Fintype.piFinset R.nodes, (∏ i, R.weight i (y i)) * ∏ c ∈ T, X c y| ≤
      price R univ * ∏ c ∈ T, H c := by
  have he (y : ι → α) : paste univ y z = y := by ext; simp [paste]
  simpa only [integral, sample_univ, he] using (bound hz (s := univ) (fun i _ => ht i)) X H hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Integral

/-! The cancellation tests available on one ordinary moment, including all partial sums over retained labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert

open Finset

open Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Zero α] {s t : Finset ι} {i j : ι}
  {U : ι → Finset α} {q : ι → α → ℝ} {z : ι → α} {F G : (ι → α) → ℝ}

/-- At each label a list of translations, its signed weights and a class of other weights
with the same gain. The factor `fee` pays for splitting a shared translation. -/
structure Rule (ι α : Type) where
  nodes : ι → Finset α
  weight : ι → α → ℝ
  allows : ι → (α → ℝ) → Prop
  gain : ι → ℝ
  fee : ι → ℝ
  own : ∀ i, allows i (weight i)
  nonneg : ∀ i, 0 ≤ gain i
  one : ∀ i, 1 ≤ fee i

/-- For labels with two endpoints in distinct moments, the interpolation matrix has
vanishing quadratic part. Only the residual kernel needs the high order cancellation. -/
structure Split [DecidableEq α] (R : Rule ι α) (i : ι) (P : α → α → ℝ) : Prop where
  cancel : ∀ x ∈ R.nodes i, R.allows i (fun y => (if x = y then 1 else 0) - P x y)
  vanish : ∀ a ∈ R.nodes i, ∀ b ∈ R.nodes i,
    ∑ x ∈ R.nodes i, R.weight i x * P x a * P x b = 0
  bound : ∑ x ∈ R.nodes i, |R.weight i x| * (1 + ∑ y ∈ R.nodes i, |P x y|) ≤ R.fee i

/-- The ordinary moment depends only on the coordinates in `J`. It gains at the specified
rate under every subfamily of permitted cancellations in `s`. -/
structure Probe (R : Rule ι α) (s J : Finset ι) (b : ℝ) (F : (ι → α) → ℝ) : Prop where
  pos : 0 ≤ b
  stable : ∀ i ∉ J, ∀ z x, F (update z i x) = F z
  bound : ∀ z ∈ Fintype.piFinset R.nodes, ∀ t ⊆ s, t ⊆ J →
    ∀ q, (∀ i ∈ t, R.allows i (q i)) →
      |integral R.nodes q t z F| ≤ b * ∏ i ∈ t, R.gain i

variable {R : Rule ι α} {J : Finset ι} {b : ℝ}

theorem Probe.mono (h : Probe R s J b F) (ht : t ⊆ s) : Probe R t J b F :=
  ⟨h.pos,h.stable,fun z hz u hu => h.bound z hz u (hu.trans ht)⟩

theorem Probe.point (h : Probe R s J b F) (hz : z ∈ Fintype.piFinset R.nodes) :
    |F z| ≤ b := by
  simpa only [integral_empty, prod_empty, mul_one] using
    h.bound z hz ∅ (empty_subset _) (empty_subset _) R.weight (fun i _ => R.own i)

theorem Probe.set (h : Probe R (insert i s) J b F) (hi : i ∉ s) (hj : i ∈ J)
    {x : α} (hx : x ∈ R.nodes i) : Probe R s J b (set i x F) := by
  refine ⟨h.pos,fun j hn z y => ?_,fun z hz t ht hJ q hq => ?_⟩
  · have he := ne_of_mem_of_not_mem hj hn
    rw [Insert.set, Insert.set, update_comm he.symm, h.stable _ hn]
  · rw [integral_set (fun he => hi (ht he))]
    refine h.bound _ (Fintype.mem_piFinset.2 fun l => ?_) t (ht.trans (subset_insert _ _)) hJ q hq
    by_cases hl : l = i
    · rwa [hl, update_self]
    · rw [update_of_ne hl]
      exact Fintype.mem_piFinset.1 hz l

theorem Probe.contract (h : Probe R (insert i s) J b F) (hi : i ∉ s) (hj : i ∈ J)
    {a : α → ℝ} (ha : R.allows i a) :
    Probe R s J (b * R.gain i) (contract R.nodes i a F) := by
  refine ⟨mul_nonneg h.pos (R.nonneg i),fun j hn z y => ?_,fun z hz t ht hJ q hq => ?_⟩
  · exact sum_congr rfl fun _ hx => congrArg _ ((h.set hi hj hx).stable j hn z y)
  · have he : i ∉ t := fun hh => hi (ht hh)
    rw [integrate he]
    have h₁ : ∀ l ∈ insert i t, R.allows l (update q i a l) := by
      intro l hl
      by_cases h' : l = i
      · rwa [h', update_self]
      rw [update_of_ne h']
      exact hq l ((mem_insert.1 hl).resolve_left h')
    exact (h.bound z hz _ (insert_subset_insert i ht) (insert_subset hj hJ) _ h₁).trans_eq
      (by rw [prod_insert he, mul_assoc])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert
end

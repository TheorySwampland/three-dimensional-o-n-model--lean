module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Thin

/-! Contributions to the rank from a prescribed subset of the partners of one vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {T : ι → ι → Set (ι → Fin 3 → ℝ)}
  {a b : ℝ} {P Q : Finset ι}

omit [DecidableEq ι] in
theorem own_mono (h : P ⊆ Q) : own T i P ≤ own T i Q :=
  Submodule.finrank_mono (Submodule.span_mono fun _ ⟨j,hj,hx⟩ => ⟨j,h hj,hx⟩)

abbrev localMean (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i : ι) (P : Finset ι) : ℝ :=
  average (fun A => own T i A) P

theorem localMean_lower (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i : ι) (Q : Finset ι) :
    Lower T i (fun P => localMean T i (P ∩ Q)) := by
  let U := fun a b => if b ∈ Q then T a b else ∅
  have hQ : ∀ b, b ∉ Q → U i b = ∅ := fun b hb => ite_eq_right hb
  have he (P : Finset ι) (hp : P ⊆ Q) : own U i P = own T i P := by
    have hx : {x | ∃ j ∈ P, ∃ w ∈ U i j, w i = x} =
        {x | ∃ j ∈ P, ∃ w ∈ T i j, w i = x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact exists_congr fun j => and_congr_right fun hj => by
        rw [show U i j = T i j from ite_eq_left (hp hj)]
    rw [own,hx,own]
  have hl : Lower U i (fun P => localMean T i (P ∩ Q)) :=
    lower_extend hQ (localMean T i) (fun P hp => by
      rw [he P hp]; exact (average_step _ P).le)
  intro P hi
  refine (hl P hi).trans (add_le_add_left (Nat.cast_le.mpr ?_) _)
  rw [← own_inter hQ P,he _ inter_subset_right]
  exact own_mono inter_subset_left

variable [Fintype ι]

/-- A lower bound for the contribution at one vertex, with the recursion needed by order_bound. -/
def Earn (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i : ι) (a : ℝ) : Prop :=
  ∃ ψ, Lower T i ψ ∧ a ≤ ψ (univ.erase i)

theorem earn (hq : i ∉ Q) (h : a ≤ localMean T i Q) : Earn T i a := by
  refine ⟨_,localMean_lower T i Q,?_⟩
  have ht : Q ⊆ univ.erase i :=
    fun j hj => mem_erase.mpr ⟨fun e => hq (e ▸ hj),mem_univ _⟩
  rwa [inter_eq_right.mpr ht]

theorem Earn.mono (h : Earn T i a) (ha : b ≤ a) : Earn T i b :=
  h.imp fun _ hv => ⟨hv.1,ha.trans hv.2⟩

theorem earn_zero (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i : ι) : Earn T i 0 :=
  ⟨fun _ => 0,fun P _ => by simp,le_rfl⟩

theorem aggregate (h₀ : ∀ i j, ∀ w ∈ T i j, ∀ k, k ≠ i → k ≠ j → w k = 0)
    {f : ι → ℝ} (h : ∀ i, Earn T i (f i)) : ∑ i, f i ≤ finrank ℝ (inside T univ) := by
  choose ψ hl he using h
  exact (sum_le_sum fun i _ => he i).trans (order_bound T h₀ ψ hl univ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

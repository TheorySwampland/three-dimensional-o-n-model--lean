module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Partition

/-! Use one actual endpoint to label each occupied child. The map is
total even on endpoints of a larger terminal set, but only the old
endpoints are required to select their own child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Budget Experiment MeasureTheory
open scoped ENNReal

variable {I : Type} {loc : I → Site} {s : Segment} {T : Finset I}

structure Children (loc : I → Site) (s : Segment) (T : Finset I) where
  reps : Finset I
  sub : reps ⊆ T
  distinct : Set.InjOn (fun i => tile s.u (loc i)) (reps : Set I)
  index : I → ↥reps
  same : ∀ i ∈ T, tile s.u (loc i) = tile s.u (loc (index i))

theorem children (loc : I → Site) (s : Segment) (ht : T.Nonempty) :
    Nonempty (Children loc s T) := by
  classical
  let f := fun i => tile s.u (loc i)
  have hs : Set.SurjOn f (T : Set I) (↑(T.image f) : Set Site) := by
    intro d hd
    exact Finset.mem_image.mp hd
  obtain ⟨U,hu,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hh (i : I) (h : i ∈ T) : ∃ j : ↥U, f i = f j := by
    obtain ⟨j,hj,hf⟩ := Finset.mem_image.mp
      (show f i ∈ U.image f by rw [he]; exact Finset.mem_image_of_mem _ h)
    exact ⟨⟨j,hj⟩,hf.symm⟩
  obtain ⟨z,hz⟩ := ht
  choose g hg using hh
  refine ⟨U,hu,hi,(fun i => if h : i ∈ T then g i h else g z hz),fun i h => ?_⟩
  rw [dite_eq_left h]
  exact hg i h

variable {K A δ : ℝ} {k₀ k : ℕ} {l : List Segment} {ω : Table}

namespace Children

variable (C : Children loc s T)

def event (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment) (ω : Table)
    (d : ↥C.reps) (z : I × List I) :=
  fresh loc K A δ k₀ k l s ω z.2 d.val

theorem measurable (d : ↥C.reps) (z : I × List I) :
    MeasurableSet (C.event K A δ k₀ k l ω d z) := measurable_fresh ..

theorem same_event (hs : s.u ≤ s.v) {b : I} (hb : b ∈ T) (w : List I) :
    C.event K A δ k₀ k l ω (C.index b) (b,w) = fresh loc K A δ k₀ k l s ω w b := by
  unfold event fresh events
  rw [test_congr (x := (C.index b).val) (y := b) hs (C.same b hb).symm]

theorem sum_bound {X : ℕ → ℝ} {η : ℝ} {J N : ℕ} {L M : List Segment}
    (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hs : s.long = false) (hA : 0 ≤ A) (hK : 0 ≤ K) (hKr : K*(2:ℝ)^s.u ≤ 2^s.v)
    {d : Site} (hp : ∀ i ∈ T, tile s.v (loc i) = d) (ω : Table) (z : I × List I) :
    (∑' i, Normal.law (C.event K A δ k₀ k (L ++ s::M) ω i z)) ≤
      ENNReal.ofReal (Normal.rate 2 1 1 (2*A) (2*K) * (k₀:ℝ)^4 * ((2:ℝ)^k₀)^2) := by
  rw [tsum_fintype,← Finset.attach_eq_univ]
  refine le_trans (le_of_eq ?_) (short_count hL hk₀ hk hδ hsm hs hA hK hKr
    (fun i hi => hp i (C.sub hi)) C.distinct ω z.2)
  exact Finset.sum_attach C.reps (fun i => Normal.law (fresh loc K A δ k₀ k (L ++ s::M) s ω z.2 i))

end Children

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end

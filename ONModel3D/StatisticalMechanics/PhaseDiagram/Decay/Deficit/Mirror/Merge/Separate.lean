module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Group

/-! The full separation input of the cumulant tower with only relative projections,
deficit-mirror.md, L6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (avg)
open Cumulant.Model (Param kernel)

variable [Fintype ι] {P : Param} {l : ℕ} {L : ι → List (Finset ι)}
  {C T : Finset (Option ι)} {F : SpinConfiguration N → ℝ} {A : ℝ}
  {G : Option ι → SpinConfiguration N → ℝ} {H : Option ι → ℝ}

/-- Every test in the restricted block has the required margin for all translations.
The radius also covers the support after smoothing the target. -/
theorem Groups.tests (h : Groups P x L) (hl : 1 ≤ l) (hj : l ≤ P.J)
    (hr : r ≤ l) (hP : P.Fits) (hc : none ∉ C) (hi : some i ∈ C) :
    ∀ U ∈ (L i).map (restrict C), some i ∈ U ∧
      Strip (padded x) C U (radius P l + P.M^r)
        (margin P l + 4 * reach P l * ((L i).map (restrict C)).length) := by
  intro U hu
  obtain ⟨V,hV,rfl⟩ := List.mem_map.1 hu
  refine ⟨mem_restrict.2 ⟨hi,h.center _ _ hV⟩, (h.gap l hl hj i V hV).restrict hc ?_⟩
  rw [List.length_map, room]
  have h₁ := Nat.pow_le_pow_right (show 0 < P.M by have := hP.three; omega) hr
  have h₂ := h.count i
  gcongr

omit [DecidableEq ι] in
theorem card_none (hc : none ∉ C) : #C ≤ Fintype.card ι := by
  have he : C ⊆ univ.map (.some : ι ↪ Option ι) := by
    intro j hj
    cases j with
    | none => exact absurd hj hc
    | some j => exact mem_map.2 ⟨j,mem_univ _,rfl⟩
  simpa using card_le_card he

/-- Apply the kernel at any earlier layer `r` to a label free in its own group at level
`l`. The total gain is the existing tower gain. -/
theorem separate (h : Groups P x L) (hrp : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits)
    (hb : (1 + 4 * (P.K:ℝ))^3 * mass P.K ≤ 1 + P.Λ) (hd : Fintype.card ι ≤ P.d)
    (hr : 1 ≤ r) (hrl : r ≤ l) (hj : l ≤ P.J) (hi : some i ∈ C) (hf : free P x L l C i)
    (ht : T ⊆ C.erase (some i))
    (hF : Measurable[sites (ball (x i) (radius P l))] F) (hA : ∀ σ, |F σ| ≤ A)
    (hG : Reads T (padded x) (radius P l) G H) :
    |∫ σ, (F σ - avg Cumulant.Model.move (kernel P.K P.M r) F σ) * ∏ q ∈ T, G q σ ∂ν.toMeasure| ≤
      P.gain l * (A * ∏ q ∈ T, H q) := by
  have hiT : some i ∉ T := fun he => notMem_erase _ _ (ht he)
  have hs : insert (some i) T ⊆ C := insert_subset hi (ht.trans (erase_subset _ _))
  have hn : none ∉ insert (some i) T := fun he => hf.1 (hs he)
  obtain ⟨n,hn₀,hc⟩ := free_clear hf hs
  have hθ := Cumulant.Model.kernel_spec hP.K hP.order hr
  have h₁ := probe_reads (x := padded x) hiT hθ hF hA hG
  have h₂ := probe_stable hrp hP hr hrl hn₀ hiT (fun he => hn (mem_insert_of_mem he)) hF hA hG
  have htest := h.tests (hr.trans hrl) hj hrl hP hn (mem_insert_self (some i) T)
  have h₃ := h₂.strips hrp hn₀ (Nat.ceil_pos.2 (gap_pos hP l)) hP.K (margin_pos P l)
    (rate_nonneg hP l) (reach_le ((card_none hn).trans hd) l) (margin_rate hP l) h₁ hc htest
  rw [probe_original hiT, probe_cap_eq hiT, ← mul_assoc, List.length_map] at h₃
  have hA₀ := (abs_nonneg _).trans (hA ν.toMeasure.nonempty_of_neZero.some)
  exact h₃.trans (mul_le_mul_of_nonneg_right (gain_budget hP hb (h.count i))
    (mul_nonneg hA₀ hG.prod_nonneg))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end

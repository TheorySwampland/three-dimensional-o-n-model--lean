module

public import ONModel3D.StatisticalMechanics.Directional.Recovery
public import ONModel3D.StatisticalMechanics.Directional.Buffer
public import ONModel3D.StatisticalMechanics.Directional.Toll
public import ONModel3D.StatisticalMechanics.Directional.DataTV
public import ONModel3D.StatisticalMechanics.Directional.DataEntropy

/-! A single pair of constants controls all observed conditional
log-density ratios, the entropy loss and the variation loss for the
same channel. Both windows are arbitrary finite sets and the two
original Gibbs states need no symmetry. See ising-ii/random.md (2)–(3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem larger_error {C D c d : ℝ} (hC : 0 < C) (h : C ≤ D) (h' : d ≤ c)
    (B S : Finset Site) : error C c B S ≤ error D d B S := by
  apply mul_le_mul h _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hC.le.trans h)
  exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h') (Nat.cast_nonneg _))

theorem errors (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B S : Finset Site) (x : SpinConfiguration N) (z : M.Record),
      avg (M.draw x) B z (M.charge B S) ≤ error C c B S ∧
      avg (M.draw x) B z (M.price B S) ≤ error C c B S := by
  obtain ⟨A,a,hA,ha,h⟩ := M.charge_mean hb
  obtain ⟨D,d,hD,hd,h'⟩ := M.price_mean hb
  exact ⟨max A D,min a d, hA.trans_le (le_max_left _ _), lt_min ha hd,
    fun B S x z =>
      ⟨(h x B S z).trans (larger_error hA (le_max_left _ _) (min_le_left _ _) B S),
       (h' x B S z).trans (larger_error hD (le_max_right _ _) (min_le_right _ _) B S)⟩⟩

theorem log_comparison (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B S : Finset Site), S ⊆ B → ∀ (x : SpinConfiguration N) (z : M.Record)
        (v w : M.Record → Boundary N) (s : M.Record → SpinConfiguration N),
        avg (M.draw x) B z (fun r =>
          |Real.log (M.reading B S r (v r) (s r)) - Real.log (M.reading B S r (w r) (s r))|) ≤
            error C c B S := by
  obtain ⟨C,c,hC,hc,h⟩ := M.errors hb
  refine ⟨C,c,hC,hc,?_⟩
  intro B S hs x z v w s
  refine le_trans (avg_mono (p := M.draw x) (fun i a => (M.prob_pos (x i) a).le) B z ?_)
    (h B S x z).1
  exact fun r => M.log_reading hb (Finset.Subset.refl B) hs r (fun _ _ _ hi hn => (hn hi).elim) (s r)

theorem comparison (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B S : Finset Site), S ⊆ B →
      ∀ μ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → IsGibbsState β ν →
        Lateral.entropy β S μ ν ≤ M.entropy B μ ν + error C c B S ∧
        CenterKernel.windowTV S μ ν ≤ M.variation B μ ν + error C c B S := by
  obtain ⟨C,c,hC,hc,h⟩ := M.errors hb
  refine ⟨C,c,hC,hc,?_⟩
  intro B S hs μ ν hg hg'
  exact ⟨(M.entropy_recovery hb hg hg' hs).trans (add_le_add le_rfl
      (M.law_average B μ _ fun x z => (h B S x z).1)),
    (M.variation_recovery hb hg hg' hs).trans (add_le_add le_rfl
      (M.law_average B μ _ fun x z => (h B S x z).2))⟩

theorem comparison_buffer (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B S : Finset Site), S ⊆ B →
      ∀ t : ℝ, (∀ i ∈ S, Real.log S.card / c + t ≤ (depth B i:ℝ)) →
      ∀ μ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ → IsGibbsState β ν →
        Lateral.entropy β S μ ν ≤ M.entropy B μ ν + C * Real.exp (-c*t) ∧
        CenterKernel.windowTV S μ ν ≤ M.variation B μ ν + C * Real.exp (-c*t) := by
  obtain ⟨C,c,hC,hc,h⟩ := M.comparison hb
  refine ⟨C,c,hC,hc,?_⟩
  intro B S hs t hd μ ν hg hg'
  have h' := h B S hs μ ν hg hg'
  have he := error_le hC hc hd
  exact ⟨h'.1.trans (add_le_add le_rfl he),h'.2.trans (add_le_add le_rfl he)⟩

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end

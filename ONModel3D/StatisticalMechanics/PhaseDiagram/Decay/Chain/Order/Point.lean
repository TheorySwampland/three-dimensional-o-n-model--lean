module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Result

/-! The all-order bound for an inserted magnetic leg. The original evaluation
point serves as the auxiliary label, outside both cutoff shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {u : Space} {p : Fin n → Space} {r : ℝ} {a : Fin 3}

theorem scale_at (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (y : Space) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (p : Fin n → Space) :
    mean i j ν R (leg f (corner R y) :: position b g p R) =
      atPoints i j ν R (start f g) (prepend y p) Finset.univ (doubles (prepend false b)) := by
  have h : corners R (prepend y p) = (Fin.cons (corner R y) (corners R p) : Fin (n+1) → Site) := by
    funext k
    exact Fin.cases rfl (fun l => by simp [corners,prepend]) k
  rw [atPoints,h,← mean_row,prepend,row_cons]
  rfl

theorem Context.scale_one (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hr : 0 < r)
    (ha : ∀ k l, k ≠ l → p k a ≠ p l a) (hu : ∀ k, u a ≠ p k a)
    (hs : ∀ k, 4 * r < ‖u - p k‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Space), (∀ k, y a ≠ p k a) → y a ≠ u a →
      ∀ᶠ R : ℕ in atTop, |mean i j ν R (leg f (corner R y) :: position b g p R)| ≤
        C * (‖y - u‖⁻¹ + ∑ k, ‖y - p k‖⁻¹) := by
  let z := slide u a r
  have hz : ‖u-z‖ = r := slide_norm _ _ hr.le
  have hin : Function.Injective (prepend z p) := by
    refine Fin.cons_injective_iff.mpr ⟨fun ⟨k,h⟩ => ?_,fun k l h => ?_⟩
    · rw [← h] at hz
      linarith [hs k]
    · exact by_contra fun hkl => ha k l hkl (by rw [h])
  have h1 (l) : u ≠ prepend z p l := by
    refine Fin.cases ?_ (fun k => ?_) l
    · exact fun h => by
        change u = z at h
        rw [← h,sub_self,norm_zero] at hz
        linarith
    · have h2 : u ≠ p k := fun h => hu k (by rw [h])
      simpa only [prepend,Fin.cons_succ] using h2
  have hf' : Admissible i (start f g) (doubles (prepend false b)) := admissible_cons hg hf
  obtain ⟨C,hC,h2⟩ := H.scale hin h1 hf' (by intro h; exact Bool.false_ne_true (Finset.mem_filter.mp h).2 : 0 ∉ doubles (prepend false b))
  refine ⟨C,hC,fun y hy hyu => ?_⟩
  have h3 : Fixed 0 (prepend z p) (prepend y p) := by
    intro l
    exact Fin.cases (by simp) (fun k _ => by simp [prepend]) l
  have h4 (l) : u a ≠ prepend y p l a := by
    refine Fin.cases ?_ (fun k => ?_) l
    · exact hyu.symm
    · simpa only [prepend,Fin.cons_succ] using hu k
  filter_upwards [h2 _ a h3 (prepend_shadow ha hy) h4] with R h5
  rw [scale_at,atPoints,abs_of_nonneg (Circle.word_nonneg H.state H.ne hf'.1
    (Growth.double_pos H.state H.ne R).le _ _ _)]
  have h6 : sourceSum (prepend y p) 0 = ∑ k, ‖y - p k‖⁻¹ := by
    rw [sourceSum,Fin.sum_univ_succ]
    simp [prepend]
  rw [h6] at h5
  exact h5


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Term

/-! The scalar Riemann error at an ordinary target multiplies a bounded
window moment. This yields the contraction of general disjoint null windows. -/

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
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {b : Fin n → Bool}
  {g : Fin n → Fin N → ℝ} {f : Fin N → ℝ}

theorem small_mono {A B : ℝ} {d : Paint N} (h : d.Small A) (hAB : A ≤ B) : d.Small B := by
  cases d with
  | leg _ _ => exact ⟨fun a => (h.1 a).trans hAB,fun x => (h.2 x).trans hAB⟩
  | tensor _ _ => exact ⟨fun a b => (h.1 a b).trans hAB,fun x => (h.2 x).trans hAB⟩

theorem small_window (d : Paint N) (h : Window L d.window) : ∃ A : ℝ, d.Small A := by
  obtain ⟨K,_,h1⟩ := h.bound
  cases d with
  | leg z ψ =>
    exact ⟨max ‖z‖ K,fun a => (norm_le_pi_norm z a).trans (le_max_left _ _),
      fun x => (h1 x).trans (le_max_right _ _)⟩
  | tensor T ψ =>
    obtain ⟨B,hB⟩ := (Set.finite_range fun z : Fin N × Fin N => ‖T z.1 z.2‖).bddAbove
    exact ⟨max B K,fun a b => (hB (Set.mem_range_self (f := fun z : Fin N × Fin N => ‖T z.1 z.2‖)
      (a,b))).trans (le_max_left _ _),fun x => (h1 x).trans (le_max_right _ _)⟩

theorem small_family (W : List (Paint N)) (h : ∀ d ∈ W, Window L d.window) :
    ∃ A : ℝ, ∀ d ∈ W, d.Small A := by
  induction W with
  | nil => exact ⟨0,by simp⟩
  | cons d W ih =>
    obtain ⟨A,hA⟩ := small_window d (h _ List.mem_cons_self)
    obtain ⟨B,hB⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨max A B,fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact small_mono hA (le_max_left _ _)
    · exact small_mono (hB _ he) (le_max_right _ _)

theorem Context.paintTail_bound (H : Context i j β ν) (hg : Admissible i g (doubles b))
    (hw : ∀ k, Window L (w k)) (k : Fin n) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ‖paint i j ν L R (paintTail i b g w k)‖ ≤ C := by
  let V := paintTail i b g w k
  have h1 (d) (hd : d ∈ V) : d.Pure ∧ Window L d.window := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hd
    rw [palette,shade_window]
    exact ⟨shade_pure _ (fun h => hg.2 l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)),hw l⟩
  obtain ⟨A,hA⟩ := small_family V fun d hd => (h1 d hd).2
  obtain ⟨C,R₀,hC⟩ := paint_bound (moment H.state H.ne H.free) L V.length A
  exact ⟨C,(eventually_ge_atTop R₀).mono fun R hR => hC R hR V le_rfl
    (fun d hd => ⟨(h1 d hd).1,hA _ hd⟩)⟩

theorem Context.term_limit (H : Context i j β ν)
    (hg : Admissible i g (doubles b)) (hw : Windows L φ w) (k : Fin n) (f : Fin N → ℝ) :
    Tendsto (fun R => (term i j ν L R f φ b g w k : ℂ) - pulledTerm i j ν L R f φ b g w k)
      atTop (𝓝 0) := by
  cases hk : b k
  · obtain ⟨C,hC⟩ := H.paintTail_bound hg hw.each k
    have ht := ((hw.each k).mul (Hit.continuous_newton hw.first.1 hw.first.2.1)).limit
    have h1 := ht.sub_const (∫ x, w k x * newton φ x)
    rw [sub_self] at h1
    have h2 := (((Complex.continuous_ofReal.tendsto _).comp h1).const_mul (skew i f (g k) : ℂ))
    rw [Complex.ofReal_zero,mul_zero] at h2
    have h3 := h2.norm.mul_const C
    rw [norm_zero,zero_mul] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC] with R hR
    rw [H.term_leg _ _ _ _ _ _ _ _ hk,norm_mul]
    exact mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  · exact tendsto_const_nhds.congr fun R => (sub_eq_zero.mpr (H.term_tensor _ _ _ _ _ _ _ _ hk)).symm

def Solved (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ)
    (v : Fin N → ℂ) (φ : Space → ℝ) (W : List (Paint N)) :=
  Tendsto (fun R => paint i j ν L R (.leg v φ :: W) -
    ((pullings (coefficient i j ν R) v φ W).map fun t => t.1 * paint i j ν L R t.2).sum)
    atTop (𝓝 0)

private theorem erase_canonical {α : Type} [BEq α] [LawfulBEq α] (s : List α) (k : α) :
    @List.erase α (@instBEqOfDecidableEq α (fun _ _ => Classical.propDecidable _)) s k =
      s.erase k := by
  simp only [List.erase_eq_eraseP]
  congr 1
  funext a
  exact Bool.eq_iff_iff.mpr (by simp)

theorem pulled_sum (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (f : Fin N → ℝ) (φ : Space → ℝ) (b : Fin n → Bool)
    (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) :
    ((pullings (coefficient i j ν R) (Circle.null i f) φ (paintRow i b g w)).map
      fun t => t.1 * paint i j ν L R t.2).sum = ∑ k, pulledTerm i j ν L R f φ b g w k := by
  rw [paintRow,Selector.Colour.pull_sum _ _ _ _ (List.nodup_finRange n) _
    (fun _ _ h => Selector.Colour.paint_perm h i j ν L R)]
  refine Finset.sum_congr (by ext k; simp) fun k _ => ?_
  rw [erase_canonical]
  rfl

theorem Context.paint_row (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hw : Windows L φ w) :
    Solved i j ν L (Circle.null i f) φ (paintRow i b g w) := by
  have ht := (Complex.continuous_ofReal.tendsto _).comp (H.average_difference hf hg hw)
  have ht' := ht.add (tendsto_finsetSum Finset.univ fun k _ => H.term_limit hg hw k f)
  rw [Finset.sum_const_zero,Complex.ofReal_zero,zero_add] at ht'
  refine ht'.congr fun R => ?_
  have he : average L R w (difference i j ν L R f φ b g) =
      average L R w (fun x => probe i j ν R f (row b g x) (sample R L φ)) -
        ∑ k, term i j ν L R f φ b g w k := by
    simp only [average,term,difference,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (s := Duration.tables L R (Fin n))]
  rw [Function.comp_apply,he,Complex.ofReal_sub,Complex.ofReal_sum,Finset.sum_sub_distrib,
    H.paint_first,pulled_sum]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end

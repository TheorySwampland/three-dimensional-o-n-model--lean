module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Support

/-! The averaged magnetic contraction, with all remaining sites still fixed.
The test is evaluated at the lattice positions on the right. -/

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
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {p : Fin n → Space}
  {b : Fin n → Bool} {g : Fin n → Fin N → ℝ} {f : Fin N → ℝ} {a : Fin 3}

def response (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) (k : Fin n) :=
  multiplier i j ν R (b k) f (g k) * mean i j ν R (reduced b g x k)

def difference (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (f : Fin N → ℝ) (φ : Space → ℝ) (b : Fin n → Bool)
    (g : Fin n → Fin N → ℝ) (x : Fin n → Site) :=
  probe i j ν R f (row b g x) (sample R L φ) -
    ∑ k, newton φ (point R (x k)) * response i j ν R f b g x k

theorem Context.response_bound (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in atTop, ∀ x, Table i κ Λ R (row b g x) →
      ∀ k, |response i j ν R f b g x k| ≤ B := by
  obtain ⟨C,hC,h1⟩ := H.bound n κ Λ hκ
  obtain ⟨D,h2⟩ := (H.free.positive H.state H.ne).norm_le
  refine ⟨2 * max D 1 * C,by positivity,?_⟩
  filter_upwards [h1,h2] with R h3 h4 x hx k
  rw [response,abs_mul]
  refine mul_le_mul ?_ (h3 _ (hx.reduced k) (reduced_length _ _ _ k))
    (abs_nonneg _) (by positivity)
  have h5 := skew_bounds hf (hg.1 k)
  rw [multiplier,abs_mul,abs_of_nonneg h5.1]
  refine mul_le_mul h5.2 ?_ (abs_nonneg _) zero_le_two
  split_ifs
  · exact h4.trans (le_max_left _ _)
  · exact (abs_one (α := ℝ)).trans_le (le_max_right _ _)

theorem Context.first_window (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hw : Windows L φ w) (hp : Inside w p)
    (ha : ∀ k l, k ≠ l → p k a ≠ p l a) :
    Tendsto (fun R => difference i j ν L R f φ b g (corners R p)) atTop (𝓝 0) := by
  have hin : Function.Injective p := by
    intro k l h
    exact by_contra fun hkl => ha k l hkl (by rw [h])
  obtain ⟨d,hd,h1⟩ := hw.gap
  have hs := (h1 p hp).1
  have h2 := H.window_bound hf (position_table hg hin) hd hs L
  obtain ⟨κ,Λ,_,hκ,h3⟩ := position_table hg hin
  obtain ⟨B,hB,h4⟩ := H.response_bound hf hg hκ Λ
  have h5 : ∀ᶠ R in atTop, ∀ k, |response i j ν R f b g (corners R p) k| ≤ B :=
    (h3.and h4).mono fun R h => h.2 _ h.1.2.1
  have h6 := hw.first.transfer (fun k h => Set.disjoint_left.mp (hw.outer k) h (hp k))
    h2 ⟨B,hB,h5⟩ hd hs (by
      filter_upwards [ae_all_iff.mpr (fun k => plane_null a (p k a))] with y hy
      exact H.rule hf hg ha hy)
  refine h6.congr fun R => ?_
  rw [integrate_eq,difference,probe_sum]
  rfl

theorem Context.difference_bound (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hw : Windows L φ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ x, OnSites w R x →
      |difference i j ν L R f φ b g x| ≤ C := by
  obtain ⟨κ,hκ,h1⟩ := hw.site_table hg
  obtain ⟨B,hB,h2⟩ := H.response_bound hf hg hκ L
  obtain ⟨M,hM,h3⟩ := H.bound (n+1) κ L hκ
  obtain ⟨K,hK,h4⟩ := hw.first.mass
  obtain ⟨D,h5⟩ := (isCompact_closedBall (0:Space) (L:ℝ)).exists_bound_of_continuousOn
    (Hit.continuous_newton hw.first.1 hw.first.2.1).continuousOn
  refine ⟨K * M + n * (|D| * B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h2,h3,h4] with R hR h6 h7 h8 x hx
  obtain ⟨ht,hy⟩ := h1 R hR x hx
  refine (abs_sub _ _).trans (add_le_add ((probe_bound (fun y h => ?_)).trans
      (mul_le_mul_of_nonneg_right h8 hM.le)) ?_)
  · exact h7 _ (ht.inserted hf (hy y h).1 (hy y h).2) (by simp [row])
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    conv_rhs => rw [← Fintype.card_fin n,← Finset.card_univ,← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    have h9 : point R (x k) ∈ Metric.closedBall (0:Space) (L:ℝ) :=
      Metric.ball_subset_closedBall ((hw.each k).2.2 (hx k))
    rw [abs_mul]
    exact mul_le_mul ((h5 _ h9).trans (le_abs_self _)) (h6 _ ht k) (abs_nonneg _) (abs_nonneg _)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Indicator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Average

/-! Uniform grid density from the support of invariant probabilities.
The grid length used to prove the bound is chosen before the starting
time, which may move arbitrarily far down the original trajectory. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {Y : ℝ → X} {K : Set X} {A : Set ℝ} {S : ℝ → X → X}
  {m δ D : X → ℝ} {r ε : ℝ}

private theorem late_sum (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) (ht : Trajectory Y K)
    (hs : ∀ {t : ℕ → ℝ} {P : X}, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ s, Tendsto (fun j => Y (t j + s)) atTop (𝓝 (S s P)))
    {g : X → ℝ} (hg : Continuous g) (hz : ∀ P ∈ fixed K S, g P = 0) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ t in atTop, (∑ i ∈ Finset.range n, g (Y (t + i * r))) ≤ ε * n := by
  obtain ⟨n, hn⟩ := h.sum_negative hk a (g := fun P => g P - ε)
    (hg.sub continuous_const).continuousOn (neg_lt_zero.mpr he)
    (fun P hP => by rw [hz P hP, zero_sub])
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  by_contra! hb
  choose t htt hbad using fun n : ℕ => frequently_atTop.mp hb (n : ℝ)
  have hu := tendsto_atTop_mono htt tendsto_natCast_atTop_atTop
  obtain ⟨P, hP, k, hk', hY⟩ := ht.extract hu
  let Q : K := ⟨P, hP⟩
  have hq (i : ℕ) : ((h.restrict r)^[i] Q).val = S (i * r) P := by
    induction i with
    | zero => simp [h.zero _ hP, Q]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change S r ((h.restrict r)^[i] Q).val = _
      rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm, h.add _ hP]
  have hv := tendsto_finsetSum (Finset.range (n + 1)) fun i _ =>
    (hg.tendsto _).comp (hs (hu.comp hk'.tendsto_atTop) hY (i * r))
  have hl := hn Q
  simp only [birkhoffSum, Set.domRestrict_apply, hq, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_range, sub_neg, mul_comm _ ε] at hl
  obtain ⟨j, hj⟩ := (hv.eventually_lt_const hl).exists
  exact (hbad (k j)).not_ge hj.le

theorem exceptional_count (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) (ht : Trajectory Y K)
    (hs : ∀ {t : ℕ → ℝ} {P : X}, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ s, Tendsto (fun j => Y (t j + s)) atTop (𝓝 (S s P)))
    (d : Peak.Gauge (fixed K S)) (ha : Avoids Y (fixed K S) A) (he : 0 < ε) (t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ m : ℕ, count A r t m ≤ ε * m + C := by
  obtain ⟨g, hg, hz, hmaj⟩ := continuous_majorant ht d ha
  obtain ⟨n, hn, hu⟩ := late_sum h hk a ht hs hg hz he
  obtain ⟨b, hb⟩ := eventually_atTop.mp hmaj
  apply grid_bound a.pos he hn _ t₀
  filter_upwards [hu, eventually_ge_atTop b] with t h₁ h₂
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h₁
  exact hb _ (h₂.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) a.pos.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

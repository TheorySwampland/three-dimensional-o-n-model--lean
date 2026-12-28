module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Unit

/-!
# From subsequential spin-two control to a uniform comparison

A potential failure of uniformity chooses the observable, support radius,
reference radius and observation radius at the same time. Compactness of
the doubling interval supplies a single ratio for the resulting sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ ε C : ℝ} {c : Part}

/-- Physical support shrinks to the insertion point in the reciprocal mesh. -/
def Shrinks (q : ℕ → Sample c ε) : Prop :=
  ∀ K : ℕ, ∀ᶠ j in atTop, K * (q j).r ≤ (q j).n

namespace Shrinks

variable {q : ℕ → Sample c ε}

theorem comp (h : Shrinks q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Shrinks (q ∘ φ) :=
  fun K => hφ.eventually (h K)

theorem grows (h : Shrinks q) : Tendsto (fun j => (q j).n) atTop atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  filter_upwards [h K] with j hj using
    (Nat.le_mul_of_pos_right K (q j).pos).trans hj

theorem size_zero (h : Shrinks q) : Tendsto (fun j => (q j).size) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun u hu => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt u⁻¹
  have hpos := (inv_pos.mpr hu).trans hK
  have hut : (1 : ℝ) / K < u := by
    rw [one_div, inv_lt_comm₀ hpos hu]
    exact hK
  filter_upwards [h K] with j hj
  have hn : 0 < ((q j).n : ℝ) := by exact_mod_cast (q j).n_pos
  rw [Real.dist_eq, sub_zero, Sample.size, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hut
  rw [div_le_div_iff₀ hn hpos, one_mul, mul_comm]
  exact_mod_cast hj

end Shrinks

/-- One common limit for the two antipodal readings. The wall prediction
at the moving observation radius pays only the response amplitude. -/
def ClusterBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ)
    (c : Part) (ε C : ℝ) : Prop :=
  ∀ q : ℕ → Sample c ε, Shrinks q →
    ∀ t ∈ Set.Icc (1 : ℝ) 2, Tendsto (fun j => (q j).ratio) atTop (𝓝 t) →
      ∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧
        Tendsto (fun j => antipodal ν Δ c (q (φ j)).X (q (φ j)).n) atTop (𝓝 L) ∧
        Tendsto (fun j => antipodal ν Δ c (q (φ j)).X (q (φ j)).k) atTop (𝓝 L) ∧
        ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop,
          ((q (φ j)).k : ℝ) ^ 3 * prediction (q (φ j)).X (q (φ j)).k ≤ C * |L| + d

private theorem eventual_pass {q : ℕ → Sample c ε} {L e : ℝ} {m : ℕ → ℕ}
    (he : 0 < e) (hm : Tendsto m atTop atTop)
    (hn : Tendsto (fun j => antipodal ν Δ c (q j).X (q j).n) atTop (𝓝 L))
    (hk : Tendsto (fun j => antipodal ν Δ c (q j).X (q j).k) atTop (𝓝 L))
    (hw : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop,
      ((q j).k : ℝ) ^ 3 * prediction (q j).X (q j).k ≤ C * |L| + d) :
    ∀ᶠ j in atTop, (q j).Pass ν Δ C e (m j) := by
  have hd := (hk.sub hn).abs
  rw [sub_self, abs_zero] at hd
  have hm' : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hm'.eventually (eventually_ge_atTop (|L| + 1)),
    hn.abs.eventually_le_const (lt_add_one _), hd.eventually_le_const he,
    hw (e / 2) (half_pos he), ((hn.abs.const_mul C).add_const e).eventually_const_le
      (add_lt_add_right (half_lt_self he) _)] with j hmj hnj hdj hwj hLj
  exact ⟨hnj.trans hmj, hdj, hwj.trans hLj⟩

/-- No uniform choice of the observable or of a convergence rate is made
in the subsequence hypothesis. -/
theorem ClusterBound.unit (h : ClusterBound ν Δ c ε C) : UnitComparison ν Δ c ε C := by
  intro e he
  by_contra hf
  push Not at hf
  choose q hq hb using fun j : ℕ => hf (j + 1) (Nat.succ_pos _)
  have hs : Shrinks q := by
    intro K
    filter_upwards [eventually_ge_atTop K] with j hj
    exact (Nat.mul_le_mul_right (q j).r (hj.trans (Nat.le_succ j))).trans (hq j)
  obtain ⟨t, ht, ψ, hψ, hv⟩ := isCompact_Icc.tendsto_subseq
    (fun j => (q j).ratio_mem)
  obtain ⟨φ, L, hφ, hn, hk, hw⟩ := h (q ∘ ψ) (hs.comp hψ.tendsto_atTop) t ht hv
  have hm : Tendsto (fun j => ψ (φ j) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ (ψ (φ j))) (hψ.comp hφ).tendsto_atTop
  obtain ⟨j, hj⟩ := (eventual_pass (q := q ∘ ψ ∘ φ) he hm hn hk hw).exists
  exact hb _ hj

theorem ClusterBound.finite (h : ClusterBound ν Δ c ε C) : FiniteComparison ν Δ c ε C :=
  h.unit.finite

theorem ClusterBound.meter (h : ClusterBound ν Δ c ε C) : MeterBound ν Δ c ε :=
  h.unit.meter

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

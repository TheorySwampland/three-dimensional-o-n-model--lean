module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Oscillation

/-!
# Common subsequence for countably many readings

Use compactness of a countable product of real intervals. The bounds
need only hold eventually for each individual coordinate, since
clipping the exceptional initial values does not change any limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff
open TopologicalSpace


variable {ι : Type} [Countable ι] {m : ℕ} {a : ℕ → Spacing}

theorem countable_subsequence (F : ι → ℕ → ℝ)
    (hb : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, |F i k| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CauchySeq (F i ∘ φ) := by
  choose M hM he using hb
  let U : ι → Set ℝ := fun i => Set.Icc (-(M i)) (M i)
  let x := fun (k : ℕ) (i : ι) => if |F i k| ≤ M i then F i k else 0
  have hc : IsCompact {y : ι → ℝ | ∀ i, y i ∈ U i} := isCompact_pi_infinite fun _ => isCompact_Icc
  have hx (k : ℕ) : x k ∈ {y | ∀ i, y i ∈ U i} := by
    intro i
    apply abs_le.mp
    unfold x
    split
    · assumption
    · rw [abs_zero]
      exact hM i
  obtain ⟨b, _, φ, hφ, hlim⟩ := hc.tendsto_subseq hx
  refine ⟨φ, hφ, fun i => ?_⟩
  have ht : Tendsto (F i ∘ φ) atTop (𝓝 (b i)) := by
    refine (tendsto_pi_nhds.mp hlim i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (he i)] with k hk
    exact ite_eq_left hk
  exact ht.cauchySeq

/-- Fixed representatives chosen on every mesh. -/
def atPoint (a : ℕ → Spacing) (F : ℕ → (Fin m → Site) → ℝ)
    (y : Config 2 m) (k : ℕ) : ℝ := F k (Stencil.site (a k) ∘ y)

theorem representatives (ha : Vanishing a) (y : Config 2 m) :
    Tendsto (fun k => position (a k) ∘ (Stencil.site (a k) ∘ y)) atTop (𝓝 y) :=
  Stencil.tendsto_config ha tendsto_const_nhds

theorem eventual_bound {F : ℕ → (Fin m → Site) → ℝ} (hf : HasCharts a F)
    (ha : Vanishing a) {y : Config 2 m} (hy : Function.Injective y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, |atPoint a F y k| ≤ M := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_injective_config m).mem_nhds hy)
  obtain ⟨M, hM, hb⟩ := hf.locallyBounded ha [] _ (isCompact_closedBall y r)
    (fun _ hz => hsub hz)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hb, (representatives ha y).eventually (closedBall_mem_nhds y hr)] with k hk hz
  exact hk _ hz

/-- All words and all dense probes are tested on one subsequence. -/
theorem dense_subsequence {d : ι → ℕ}
    {F : ∀ i, ℕ → (Fin (d i) → Site) → ℝ}
    (hf : ∀ i, HasCharts a (F i)) (ha : Vanishing a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i r,
      Function.Injective (denseSeq (Config 2 (d i)) r) →
      CauchySeq (atPoint a (F i) (denseSeq (Config 2 (d i)) r) ∘ φ) := by
  let I := {p : ι × ℕ // Function.Injective (denseSeq (Config 2 (d p.1)) p.2)}
  let Y := fun p : I => atPoint a (F p.val.1) (denseSeq (Config 2 (d p.val.1)) p.val.2)
  obtain ⟨φ, hφ, hY⟩ := countable_subsequence Y fun p => eventual_bound (hf _) ha p.property
  exact ⟨φ, hφ, fun i r h => hY ⟨(i, r), h⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end

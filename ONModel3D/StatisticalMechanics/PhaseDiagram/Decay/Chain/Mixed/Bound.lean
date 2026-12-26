module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Echo

/-! The empty word on the far side of a plane gives a bound on the mean by reflection
Cauchy. This also handles odd numbers of tensors and does not impose a partition of the
internal colours. -/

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
  {R : ℕ} {κ L : ℝ} {W : List (Label N)}

open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le)

/-- The set of sites of a mixed word. -/
def support (W : List (Label N)) : Finset Site := (W.map Label.site).toFinset

theorem mem_support {x : Site} : x ∈ support W ↔ ∃ d ∈ W, d.site = x := by
  simp [support]

theorem local_value (W : List (Label N)) (σ τ : SpinConfiguration N)
    (hs : Set.EqOn σ τ (support W)) : value i j ν R W σ = value i j ν R W τ :=
  value_congr fun d hd => hs (show d.site ∈ support W from mem_support.mpr ⟨d,hd,rfl⟩)

/-- Comparison with the constant observable. -/
theorem mean_square (h : Threshold.BoundaryState β ν) {m : Normal} {k : ℤ}
    (hs : ∀ d ∈ W, k ≤ m.ht d.site) :
    mean i j ν R W ^ 2 ≤ echo ν m k (value i j ν R W) := by
  have h1 := complex_sq_le (Growth.reflected h).1 m (k := k) le_rfl
    (A := ∅) (B := (support W : Set Site)) Set.finite_empty (Set.empty_subset _)
    (support W).finite_toSet (by
      intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_support.mp hx
      exact hs d hd) (F := fun _ => 1) (G := value i j ν R W) continuous_const (fun _ _ _ => rfl)
      (continuous_value W) (local_value W)
  have h2 := (continuous_value (i := i) (j := j) (ν := ν) (R := R) W).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h3 : mean i j ν R W = ∫ σ, (value i j ν R W σ).re ∂ν.toMeasure :=
    (integral_re h2).symm
  rw [h3]
  simpa only [echo,one_mul,Complex.conj_re,map_one,Complex.one_re,integral_const,
    probReal_univ,one_smul] using h1

/-- Uniform bounds for all mixed words of fixed length, off the diagonals. -/
theorem Context.bound (H : Context i j β ν) (n : ℕ) (κ L : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ W : List (Label N),
      Table i κ L R W → W.length ≤ n → |mean i j ν R W| ≤ C := by
  let K : ℕ := ⌈2 * |L| + κ⌉₊
  have hK : 2 * |L| + κ ≤ K := Nat.le_ceil _
  obtain ⟨C,hC,h1⟩ := H.echo_bound n κ |L| K hκ (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨√C,Real.sqrt_pos.mpr hC,?_⟩
  filter_upwards [h1] with R hr W hW hn
  let k : ℤ := -(K : ℤ) * R
  have hk : (k : ℝ) = -(K : ℝ) * R := by simp [k]
  have hs (d) (hd : d ∈ W) : (k : ℝ) + κ * R ≤ ((Normal.axis 0).ht d.site : ℝ) := by
    rw [Normal.axis_ht,hk]
    push_cast
    have h2 := (abs_le.mp ((coord_le d.site 0).trans (hW.size d hd))).1
    have h3 := mul_le_mul_of_nonneg_right (show 2 * L + κ ≤ K by linarith [le_abs_self L])
      (Nat.cast_nonneg (α := ℝ) R)
    linarith
  have h2 := hr W (.axis 0) k (-1) (hW.mono le_rfl (le_abs_self _)) hn
    (by rw [hk,abs_mul,abs_neg,Nat.abs_cast,Nat.abs_cast]) (.inr rfl) (fun d hd => by linarith [hs d hd])
  refine Real.abs_le_sqrt ((mean_square H.state (m := .axis 0) (k := k) (fun d hd => ?_)).trans h2)
  exact_mod_cast (le_trans (le_add_of_nonneg_right (by positivity)) (hs d hd))

/-- The numbered version of the bound. -/
theorem table_labels {n : ℕ} (f : Fin n → Fin N → ℝ) {x : Fin n → Site} {s D : Finset (Fin n)}
    (hf : Admissible i f D) (hx : ∀ k ∈ s, ‖x k‖ ≤ L * R)
    (hd : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → κ * R ≤ dist (x k) (x l)) :
    Table i κ L R (labels f x s D) := by
  refine ⟨fun d h => ?_,fun d h => ?_,List.pairwise_map.mpr
    (s.nodup_toList.pairwise_of_forall_ne fun k hk l hl => hd k (Finset.mem_toList.mp hk)
      l (Finset.mem_toList.mp hl))⟩
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact ⟨hf.1 k,fun h => hf.2 k (of_decide_eq_true h)⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact hx k (Finset.mem_toList.mp hk)

theorem Context.word_bound (H : Context i j β ν) (n : ℕ) (κ L : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (x : Fin n → Site) (f : Fin n → Fin N → ℝ)
      (s D : Finset (Fin n)), D ⊆ s → Admissible i f D → (∀ k ∈ s, ‖x k‖ ≤ L * R) →
      (∀ k ∈ s, ∀ l ∈ s, k ≠ l → κ * R ≤ dist (x k) (x l)) →
        |Circle.word i j ν R f x s D| ≤ C := by
  obtain ⟨C,hC,h1⟩ := H.bound n κ L hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [h1] with R hr x f s D hD hf hx hd
  rw [← mean_labels i j ν R f x hD]
  exact hr _ (table_labels f hf hx hd) (by
    rw [labels,List.length_map,Finset.length_toList]
    exact s.card_le_univ.trans_eq (Fintype.card_fin n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end

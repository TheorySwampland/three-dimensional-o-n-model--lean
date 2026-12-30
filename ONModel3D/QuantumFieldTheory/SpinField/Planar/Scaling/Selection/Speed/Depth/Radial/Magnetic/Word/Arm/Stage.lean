module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Lift

/-! Assemble a measured series from the unweighted directional
estimates. The linear cutoff for each degree is chosen before the
growth allowance. Only a bounded initial range uses the crude bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Filter Network Meet.Weight WordJet PowerSeries
open Finset Real
open scoped Topology

variable {X κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → X → Direction} {P : F.Tone → ℝ} {r : ℕ → F.Tone → ℝ}
    {a : Rate} {u : ℕ → ℝ} {β : ℝ} {z : ℕ → Table.Map F.Tone}

/-- The unweighted estimates use one family of scalar directional
words for the last layer, every refinement, and every perturbed tree. -/
structure Stage (l : Filter ℕ) (F : Flow.Frame κ) (A : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → F.Tone → X → Direction) (r : ℕ → F.Tone → ℝ)
    (a : Rate) (C H : ℝ) : Prop where
  initial : 1 ≤ C
  expense : 0 ≤ H
  graded : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Graded (p s j t)
  measurable : ∀ k, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, ‖x‖ ≤ 1 →
    Measurable ((Layer.region F.size (A s) C j).indicator (fun t => coeff k (p s j t x)))
  coarse : ∀ k, ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ A s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → |coeff k (p s j t x)| ≤ K * exp (H * F.size t + ε * j)
  actual : ∃ c > (0:ℝ), ∃ L : ℝ, ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    |coeff 0 (p s (N s) t 0) - r s t| ≤ exp (L * F.size t - c * N s)
  successive : ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ L : ℝ,
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
      ∀ x, ‖x‖ ≤ 1 → |coeff k (p s j t x) - coeff k (p s (j+1) t x)| ≤ exp (L * F.size t - c*j)
  tree : ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ L : ℝ,
    ∀ ε > (0:ℝ), ∃ J : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), J ≤ j →
        ∀ x, ‖x‖ ≤ 1 → a.Trial F k j t ε c L (p s j t x)

namespace Stage

variable (h : Stage l F A N p r a C H)
include h

theorem terminal (hr : Room l u A N) : Layer.Returns l F A N (layers p) (a.price F) r := by
  obtain ⟨c,hc,L,ht⟩ := h.actual
  obtain ⟨D,hD,hd⟩ := allowance F a.factor a.pos hc L
  refine returns ⟨c/2,half_pos hc,1,zero_le_one,?_⟩
  filter_upwards [ht,h.graded,hr.depths C h.initial,hr.depths D hD] with s hs hg h₁ h₂ t ht
  refine ⟨hg t ht _ (mem_Icc.mpr ⟨(start_mono h.initial ht).trans h₁,le_rfl⟩),?_⟩
  rw [one_mul]
  exact (hs t ht).trans (hd t _ ((start_mono hD ht).trans h₂))

omit [FiniteDimensional ℝ X] in
theorem growth (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val) (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ K₀ ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
        |coeff k (p s j t x)| ≤ K₀ * exp (ε * j) * a.price F t := by
  obtain ⟨D,_,c,hc,L,ht⟩ := h.tree k
  obtain ⟨E,_,he⟩ := a.long F hA hB hc L
  let M := max C (max D E)
  have hm : 1 ≤ M := h.initial.trans (le_max_left _ _)
  refine ⟨M,hm,fun ε hε => ?_⟩
  obtain ⟨J,hj⟩ := ht ε hε
  obtain ⟨K,hK,hb⟩ := h.coarse k ε hε
  let K₁ := K * exp ((H + |log a.r|)*J)
  refine ⟨max K₁ (a.T+a.T+1),(mul_nonneg hK (exp_pos _).le).trans (le_max_left _ _),?_⟩
  filter_upwards [hj,hb] with s hs hu t h₀ j h₁ x hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h₁
  have hp : 0 ≤ a.price F t := (price_pos a.factor a.pos t).le
  have hle {B : ℝ} (h : B ≤ M) := (Layer.later (F.size_nonneg t) h).trans h₁
  by_cases hJ : J ≤ j
  · have hf := hs t h₀ j (mem_Icc.mpr ⟨hle ((le_max_left D E).trans (le_max_right _ _)),h₂⟩) hJ x hx
    exact (he k t j (hle ((le_max_right D E).trans (le_max_right _ _))) ε hε _ hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (exp_pos _).le) hp)
  have hj' := (Meet.Weight.lower hm (F.size_nonneg t)).trans (Nat.cast_le.mpr h₁)
  have hs' := hu t h₀ j (mem_Icc.mpr ⟨hle (le_max_left _ _),h₂⟩) x hx
  have hf := early (ε := ε) a.factor a.pos h.expense t hj' (le_of_not_ge hJ)
  refine (hs'.trans (mul_le_mul_of_nonneg_left hf hK)).trans ?_
  rw [← mul_assoc K,← mul_assoc K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (exp_pos _).le) hp

theorem steps (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val) :
    Layer.Steps l F A N (layers p) (a.price F) := by
  refine Arm.steps (fun t => (price_pos a.factor a.pos t).le) fun k => ?_
  obtain ⟨D,hD,c,hc,L,ht⟩ := h.successive k
  obtain ⟨E,_,he⟩ := allowance F a.factor a.pos hc L
  obtain ⟨G,_,hg⟩ := h.growth hA hB k
  let M := max D (max E G)
  have hle (t : F.Tone) {B : ℝ} (h : B ≤ M) := Layer.later (F.size_nonneg t) h
  refine ⟨M,hD.trans (le_max_left _ _),c/2,half_pos hc,1,zero_le_one,?_,?_⟩
  · filter_upwards [ht] with s hs t h₀ j hj x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    rw [one_mul]
    exact (hs t h₀ j (mem_Ico.mpr ⟨(hle t (le_max_left _ _)).trans h₁,h₂⟩) x hx).trans
      (he t j ((hle t ((le_max_left E G).trans (le_max_right _ _))).trans h₁))
  intro ε hε
  obtain ⟨K,hK,hg'⟩ := hg ε hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hg'] with s hs t ht j hj x hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact hs t ht j (mem_Icc.mpr ⟨(hle t ((le_max_right E G).trans (le_max_right _ _))).trans h₁,h₂⟩) x hx

theorem certified (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hr : Room l u A N) (hβ : 0 < β) (hcost : a.C * (a.T+a.T) ≤ F.cost)
    (hq : a.r ≤ Flow.markPrice F.ratio.val) (hz : Layer.Records l F β A r z) :
    ∃ v, Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (layers p)) v C ∧
      Data l (Layer.chart F) A N (raw (Layer.chart F) z A N v) z v :=
  Layer.certified hr hβ (a.factor.trans hcost)
    (Layer.price_le (zero_le_one.trans a.factor) hcost a.pos.le hq) h.initial h.expense
    (crude h.coarse) (h.steps hA hB) (h.terminal hr) hz (Arm.measurable h.measurable)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price
import Mathlib.Tactic.Ring

/-! Convert scalar unweighted estimates into table estimates using
one common price. Refinement and growth may begin at different depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real
open Critical NonGaussian
open Selection.Path (origin)

variable {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {β δ C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

/-- Read every scalar layer in the same width. -/
def weigh (F : Flow.Frame κ) (β : ℝ) (p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ)
    (s j : ℕ) (t : F.Tone) : FormalMultilinearSeries ℝ X ℝ :=
  (load F β t)⁻¹ • p s j t

theorem weigh_crude (h : Crude l F.size A N p C H) (hC : 1 ≤ F.cost) (hβ : 0 ≤ β) :
    Crude l F.size A N (weigh F β p) C (H + |log (Flow.markPrice F.ratio.val)|) := by
  intro i ε hε
  obtain ⟨K,hK,h'⟩ := h i ε hε
  refine ⟨K,hK,?_⟩
  filter_upwards [h'] with s hs t ht j hj
  change ‖(load F β t)⁻¹ • p s j t i‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (load_pos F β t)).le]
  refine (mul_le_mul (inverse_bound hC hβ t) (hs t ht j hj) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

/-- Finite-depth estimates with a price for the unweighted magnetic word. -/
def Steps (l : Filter ℕ) (F : Flow.Frame κ) (A : ℕ → ℝ) (N : ℕ → ℕ)
    (p : ℕ → ℕ → F.Tone → FormalMultilinearSeries ℝ X ℝ) (P : F.Tone → ℝ) : Prop :=
  ∀ i, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ),
    (∀ᶠ s in l, ∀ t, F.size t ≤ A s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
      ‖p s j t i - p s (j+1) t i‖ ≤ K * exp (-c * j) * P t) ∧
    ∀ ε > (0:ℝ), ∃ K₀ ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ‖p s j t i‖ ≤ K₀ * exp (ε * j) * P t

variable {P : F.Tone → ℝ}

theorem normalize_drop {t : F.Tone} {x : X} {M : ℝ} (hP : ∀ t, P t ≤ load F 0 t)
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (h : ‖x‖ ≤ M * P t) :
    ‖(load F β t)⁻¹ • x‖ ≤ M :=
  (normalize_le (h.trans (mul_le_mul_of_nonneg_left (hP t) hM)) β).trans
    (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hβ (F.size_nonneg t)))))

theorem Steps.sharp (h : Steps l F A N p P) (hP : ∀ t, P t ≤ load F 0 t) (hβ : 0 < β) :
    Sharp l F.size A N (weigh F β p) := by
  intro i
  obtain ⟨D,hD,c,hc,K,hK,h₁,h₂⟩ := h i
  refine ⟨D,hD,c,hc,K,hK,β,hβ,?_,?_⟩
  · filter_upwards [h₁] with s hs t ht j hj
    have hf := normalize_drop hP hβ.le (mul_nonneg hK (exp_pos _).le) (hs t ht j hj)
    rw [smul_sub] at hf
    exact hf
  intro ε hε
  obtain ⟨K₀,h₀,hg⟩ := h₂ ε hε
  refine ⟨K₀,h₀,?_⟩
  filter_upwards [hg] with s hs t ht j hj
  have hx := (hs t ht j hj).trans (mul_le_mul_of_nonneg_left
    (hP t) (mul_nonneg h₀ (exp_pos _).le))
  rw [sub_eq_add_neg,exp_add,← mul_assoc]
  exact normalize_le hx β

theorem weigh_measurable (β : ℝ)
    (h : ∀ i, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, Measurable
      ((region F.size (A s) C j).indicator (fun t => p s j t i x))) :
    ∀ i, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, Measurable
      ((region F.size (A s) C j).indicator (fun t => weigh F β p s j t i x)) := by
  intro i
  filter_upwards [h i] with s hs j hj x
  have hf := (measurable_load F β).inv.mul (hs j hj x)
  have he : (region F.size (A s) C j).indicator (fun t => weigh F β p s j t i x) =
      fun t => (load F β t)⁻¹ * (region F.size (A s) C j).indicator (fun u => p s j u i x) t := by
    funext t
    by_cases ht : t ∈ region F.size (A s) C j
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      rfl
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,mul_zero]
  rw [he]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end

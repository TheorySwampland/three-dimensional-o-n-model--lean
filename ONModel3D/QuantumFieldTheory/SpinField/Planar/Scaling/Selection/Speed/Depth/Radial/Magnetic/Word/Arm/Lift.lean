module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Certified

/-! Scalar directional estimates suffice for all required table
estimates. Degree-dependent interpolation costs are incurred once per
graph, outside the price of the legs and marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Filter Network Meet.Weight WordJet PowerSeries
open Finset Real
open scoped Topology

variable {X κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {C H : ℝ} {A : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → X → Direction} {P : F.Tone → ℝ} {r : ℕ → F.Tone → ℝ}

def layers (p : ℕ → ℕ → F.Tone → X → Direction) (s j : ℕ) (t : F.Tone) :=
  represent (p s j t)

theorem crude (h : ∀ k, ∀ ε > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
    ∀ t, F.size t ≤ A s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
    ∀ x, ‖x‖ ≤ 1 → |coeff k (p s j t x)| ≤ K * exp (H * F.size t + ε * j)) :
    Layer.Crude l F.size A N (layers p) C H := by
  intro k ε he
  obtain ⟨K,hK,h'⟩ := h k ε he
  refine ⟨‖(sample X k).restore‖ * K,mul_nonneg (norm_nonneg (sample X k).restore) hK,?_⟩
  filter_upwards [h'] with s hs t ht j hj
  rw [mul_assoc]
  exact represent_bound (mul_nonneg hK (exp_pos _).le) (hs t ht j hj)

theorem steps (hP : ∀ t, 0 ≤ P t)
    (h : ∀ k, ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ),
      (∀ᶠ s in l, ∀ t, F.size t ≤ A s → ∀ j ∈ Ico (Meet.Weight.start D (F.size t)) (N s),
        ∀ x, ‖x‖ ≤ 1 → |coeff k (p s j t x) - coeff k (p s (j+1) t x)| ≤
          K * exp (-c * j) * P t) ∧
      ∀ ε > (0:ℝ), ∃ K₀ ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
        ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
          |coeff k (p s j t x)| ≤ K₀ * exp (ε * j) * P t) :
    Layer.Steps l F A N (layers p) P := by
  intro k
  obtain ⟨D,hD,c,hc,K,hK,h₁,h₂⟩ := h k
  refine ⟨D,hD,c,hc,‖(sample X k).restore‖ * K,mul_nonneg (norm_nonneg (sample X k).restore) hK,?_,?_⟩
  · filter_upwards [h₁] with s hs t ht j hj
    rw [layers,layers,← represent_sub,mul_assoc ‖_‖,mul_assoc ‖_‖]
    refine represent_bound (mul_nonneg (mul_nonneg hK (exp_pos _).le) (hP t)) fun x hx => ?_
    rw [Pi.sub_apply,map_sub]
    exact hs t ht j hj x hx
  intro ε he
  obtain ⟨K₀,h₀,h'⟩ := h₂ ε he
  refine ⟨‖(sample X k).restore‖ * K₀,mul_nonneg (norm_nonneg (sample X k).restore) h₀,?_⟩
  filter_upwards [h'] with s hs t ht j hj
  rw [mul_assoc ‖_‖,mul_assoc ‖_‖]
  exact represent_bound (mul_nonneg (mul_nonneg h₀ (exp_pos _).le) (hP t)) (hs t ht j hj)

theorem returns (h : ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
    Graded (p s (N s) t) ∧
    |coeff 0 (p s (N s) t 0) - r s t| ≤ K * exp (-c * N s) * P t) :
    Layer.Returns l F A N (layers p) P r := by
  obtain ⟨c,hc,K,hK,h'⟩ := h
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [h'] with s hs t ht
  obtain ⟨hg,he⟩ := hs t ht
  change |represent (p s (N s) t) 0 (fun _ => 0) - r s t| ≤ _
  rw [hg.diagonal]
  exact he

theorem measurable (h : ∀ k, ∀ᶠ s in l, ∀ j ≤ N s, ∀ x, ‖x‖ ≤ 1 →
    Measurable ((Layer.region F.size (A s) C j).indicator (fun t => coeff k (p s j t x)))) :
    ∀ k, ∀ᶠ s in l, ∀ j ≤ N s, ∀ y,
      Measurable ((Layer.region F.size (A s) C j).indicator (fun t => layers p s j t k y)) := by
  intro k
  filter_upwards [h k] with s hs j hj
  exact represent_measurable (hs j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end

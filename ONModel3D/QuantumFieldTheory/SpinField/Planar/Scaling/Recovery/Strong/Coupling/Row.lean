module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Threshold
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Mean-square consistency for every function of a fixed row.
The finite row space supplies one deterministic dominating constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling

open Critical Filter MeasureTheory
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}

theorem row_measurable (b : ℕ → Cut) (j : ℕ) (u : Cell.Row j → ℝ)
    (hG : Measurable G) :
    Measurable (fun ξ => u (Cell.read b j (G ξ))) :=
  (measurable_of_finite u).comp ((Cell.measurable_read b j).comp hG)

theorem row_bound {j : ℕ} (u : Cell.Row j → ℝ) (r : Cell.Row j) :
    ‖u r‖ ≤ ∑ s, ‖u s‖ :=
  Finset.single_le_sum (f := fun s => ‖u s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ r)

variable [IsProbabilityMeasure ρ]

theorem row_square (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (b : ℕ → Cut) (j : ℕ) (u : Cell.Row j → ℝ) (hG : Measurable G) :
    Integrable (fun ξ => (u (Cell.read b j (G ξ)))^2) ρ := by
  refine Integrable.of_bound ((row_measurable b j u hG).pow_const 2).aestronglyMeasurable
    ((∑ r, ‖u r‖)^2) (ae_of_all _ fun ξ => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (row_bound _ _) _

theorem row_of_tests (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Generates μ b)
    (ht : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (b i).test)
      atTop (fun ξ => G ξ (b i).test)) (j : ℕ) (u : Cell.Row j → ℝ) :
    Tendsto (fun n => ∫ ξ, (u (Cell.read b j (F n ξ)) - u (Cell.read b j (G ξ)))^2 ∂ρ)
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨v,_,hv⟩ := extract (F := fun n => F (s n)) hG hlaw hb (fun i => (ht i).comp hs) j
  let R := ∑ r, ‖u r‖
  let E (n : ℕ) (ξ : Ξ) :=
    (u (Cell.read b j (F (s (v n)) ξ)) - u (Cell.read b j (G ξ)))^2
  have hE (n : ℕ) : Measurable (E n) :=
    ((row_measurable b j u (hF _)).sub (row_measurable b j u hG)).pow_const 2
  have hbound (n : ℕ) (ξ : Ξ) : ‖E n ξ‖ ≤ (R+R)^2 := by
    unfold E
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (row_bound u _) (row_bound u _))) _
  have hzero : ∀ᵐ ξ ∂ρ, Tendsto (fun n => E n ξ) atTop (𝓝 0) := by
    filter_upwards [hv] with ξ hξ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hξ] with n hn
    have he : Cell.read b j (F (s (v n)) ξ) = Cell.read b j (G ξ) :=
      funext fun i => hn i.val i.isLt
    simp [E,he]
  have h := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => 0)
    (fun _ => (R+R)^2) (fun n => (hE n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hbound n)) hzero
  rw [integral_zero] at h
  exact ⟨v,h⟩

theorem row (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Generates μ b)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f)
      atTop (fun ξ => G ξ f)) (j : ℕ) (u : Cell.Row j → ℝ) :
    Tendsto (fun n => ∫ ξ, (u (Cell.read b j (F n ξ)) - u (Cell.read b j (G ξ)))^2 ∂ρ)
      atTop (𝓝 0) :=
  row_of_tests hF hG hlaw hb (fun i => ht (b i).test) j u

theorem row_ae (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Generates μ b)
    (ht : ∀ᵐ ξ ∂ρ, Tendsto (fun n => F n ξ) atTop (𝓝 (G ξ)))
    (j : ℕ) (u : Cell.Row j → ℝ) :
    Tendsto (fun n => ∫ ξ, (u (Cell.read b j (F n ξ)) - u (Cell.read b j (G ξ)))^2 ∂ρ)
      atTop (𝓝 0) := by
  refine row hF hG hlaw hb (fun f => ?_) j u
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => ((continuous_eval_const f).measurable.comp (hF n)).aestronglyMeasurable) ?_
  exact ht.mono fun ξ hξ => ((continuous_eval_const f).tendsto _).comp hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling

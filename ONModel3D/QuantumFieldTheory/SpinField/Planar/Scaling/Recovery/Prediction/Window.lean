module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition

/-! One tolerance and one prefix length handle arbitrary weights in
the cube, including mesh-dependent supports and signs. The estimate
works along any filter that realizes the prescribed limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction

open Critical Filter MeasureTheory Cell Scaling Stress.Fixed.Construction
open scoped Topology

variable {μ : FieldLaw 2} {b : ℕ → Cut} {f : SpinTest 2} {C d : ℝ}

theorem limiting (hb : Generates μ b) (hf : Inside f) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∃ g : Row j → ℝ,
      (∫ ω, cost (ω f) (g (read b j ω)) ∂μ.toMeasure) < d := by
  obtain ⟨u,hu,he⟩ := hb.2 f hf
  filter_upwards [on_bits (μ.map (bits b)).toMeasure hu hd] with j hj
  obtain ⟨g,hg⟩ := hj
  refine ⟨g,?_⟩
  have hm : Measurable (fun x : ℕ → Bool => g (fun i => x i.val)) :=
    (measurable_of_finite g).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)
  rw [ProbabilityMeasure.toMeasure_map,integral_map (measurable_bits b).aemeasurable
    (integrable_cost _ hu hm).aestronglyMeasurable] at hg
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hg
  filter_upwards [he] with ω hω
  rw [hω]
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {ι : Type*} {l : Filter ι} {a : ι → Spacing}

def row (b : ℕ → Cut) (j : ℕ) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : Spacing) (σ : SpinConfiguration 2) := read b j ((z a).val • S a σ)

theorem measurable_row (hS : IsRawField S) (b : ℕ → Cut) (j : ℕ)
    (z : Spacing → Spacing) (a : Spacing) : Measurable (row b j S z a) :=
  (measurable_read b j).comp (lattice_scaled hS z a).1

theorem smooth (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ))
    (hb : Generates μ b) (hf : Inside f) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∃ g : Row j → ℝ, ∀ᶠ i in l,
      (∫ σ, cost (((z (a i)).val • S (a i) σ) f) (g (row b j S z (a i) σ)) ∂ν.toMeasure) < d := by
  filter_upwards [limiting hb hf hd] with j hj
  obtain ⟨g,hg⟩ := hj
  let F := fun ω : Field 2 => cost (ω f) (g (read b j ω))
  have hc : Continuous fun ω : Field 2 => ω f := continuous_eval_const f
  have hm : Measurable F := measurable_const.min
    (hc.measurable.sub ((measurable_of_finite g).comp (measurable_read b j))).norm
  have ha : ∀ ω, 0 < Limit.weight b j ω → ContinuousAt F ω := by
    intro ω hw
    exact continuousAt_const.min
      (hc.continuousAt.sub ((Limit.locally_constant hw).fun_comp g).continuousAt).abs
  exact ⟨g,(Limit.lattice_integral hS h hb hm ha zero_le_one fun _ =>
    (Real.norm_of_nonneg (cost_nonneg _ _)).trans_le (cost_le ..)).eventually_lt_const hg⟩

theorem window (hS : IsRawField S) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    (hs : Smooth.Net ν S z) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      ∀ (V : Finset Site), (V : Set Site) ⊆ location (a i) ⁻¹' cube →
        ∀ w : Site → ℝ, (∀ x ∈ V, |w x| ≤ C * (a i).val ^ 3 * (z (a i)).val) →
          ∀ k : Fin 2, ∃ g : Row j → ℝ,
            (∫ σ, cost (Signal.field V w k σ) (g (row b j S z (a i) σ)) ∂ν.toMeasure) < d := by
  obtain ⟨I,hI,hn⟩ := hs C (d/2) hC (half_pos hd)
  have hI' := (eventually_all_finset I).mpr fun f hf => smooth hS h hb (hI f hf) (half_pos hd)
  filter_upwards [hI'] with j hj
  choose g hg using hj
  filter_upwards [ha.eventually hn,eventually_all.mpr fun f : ↥I => hg f.val f.property] with i hi hi' V hv w hw k
  obtain ⟨f,hf,hf'⟩ := hi V hv w hw k
  let X := Signal.field V w k
  let Y := fun σ => ((z (a i)).val • S (a i) σ) f
  let G := fun σ => g f hf (row b j S z (a i) σ)
  have hX : Continuous X := Signal.continuous_field ..
  have hY : Continuous Y := (continuous_eval_const f).comp ((lattice_scaled hS z).continuous _)
  have hG : Measurable G := (measurable_of_finite _).comp (measurable_row hS b j z _)
  have h₁ := (hX.sub hY).abs.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ := integrable_cost ν.toMeasure hY.measurable hG
  refine ⟨g f hf,(integral_mono (integrable_cost _ hX.measurable hG) (h₁.fun_add h₂)
    (fun σ => cost_step (X σ) (Y σ) (G σ))).trans_lt ?_⟩
  rw [integral_add h₁ h₂]
  exact (add_lt_add_of_le_of_lt hf' (hi' ⟨f,hf⟩)).trans_eq (add_halves d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction
end

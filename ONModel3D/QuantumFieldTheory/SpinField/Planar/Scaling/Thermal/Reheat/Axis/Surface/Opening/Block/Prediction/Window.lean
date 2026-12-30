module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition

/-! A fixed initial magnetic record suffices to read all the noisy
samples on the tail of the varying rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Prediction

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical Filter MeasureTheory Cell Stress.Fixed.Construction
open Recovery.Prediction (cost on_bits integrable_cost row measurable_row cost_nonneg
  cost_step cost_le)
open QFTInfra.Foundation
open scoped Topology

open Stress.Fixed
open Recovery.Block.Prediction (Sample)
local notation "Ω" => SpinConfiguration 2

variable {noise : ProbabilityMeasure ℝ} {D U : Set (Point 2)} {μ : FieldLaw 2} {b : ℕ → Cut} {f : SpinTest 2} {C d : ℝ}

variable {ν : ℕ → ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : ℕ → Spacing} {a : ℕ → Spacing}

theorem smooth (hS : IsRawField S) (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ))
    (hb : Generates D μ b) (hf : Inside D f) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∃ g : Row j → ℝ, ∀ᶠ i in atTop,
      (∫ σ, cost (((z i).val • S (a i) σ) f) (g (row b j S (fun _ => z i) (a i) σ)) ∂(ν i).toMeasure) < d := by
  filter_upwards [Recovery.Block.Prediction.limiting hb hf hd] with j hj
  obtain ⟨g,hg⟩ := hj
  let F := fun ω : Field 2 => cost (ω f) (g (read b j ω))
  have hc : Continuous fun ω : Field 2 => ω f := continuous_eval_const f
  have hm : Measurable F := measurable_const.min
    (hc.measurable.sub ((measurable_of_finite g).comp (measurable_read b j))).norm
  have ha : ∀ ω, 0 < Recovery.Limit.weight b j ω → ContinuousAt F ω := by
    intro ω hw
    exact continuousAt_const.min
      (hc.continuousAt.sub ((Recovery.Limit.locally_constant hw).fun_comp g).continuousAt).abs
  exact ⟨g,(Block.Limit.lattice_integral hS h hb hm ha zero_le_one fun _ =>
    (Real.norm_of_nonneg (cost_nonneg _ _)).trans_le (cost_le ..)).eventually_lt_const hg⟩

theorem window (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    (hs : Infrared.Moving.Net D ν S z a) (hU : IsCompact U) (hu : U ⊆ D) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in atTop,
      ∀ (V : Finset Site), (V : Set Site) ⊆ location (a i) ⁻¹' U →
        ∀ w : Site → ℝ, (∀ x ∈ V, |w x| ≤ C * (a i).val ^ 3 * (z i).val) →
          ∀ k : Fin 2, ∃ g : Row j → ℝ,
            (∫ σ, cost (Signal.field V w k σ) (g (row b j S (fun _ => z i) (a i) σ)) ∂(ν i).toMeasure) < d := by
  obtain ⟨I,hI,hn⟩ := hs U hU hu C (d/2) hC (half_pos hd)
  have hI' := (eventually_all_finset I).mpr fun f hf => smooth hS h hb (hI f hf) (half_pos hd)
  filter_upwards [hI'] with j hj
  choose g hg using hj
  filter_upwards [hn,eventually_all.mpr fun f : ↥I => hg f.val f.property] with i hi hi' V hv w hw k
  obtain ⟨f,hf,hf'⟩ := hi V hv w hw k
  let X := Signal.field V w k
  let Y := fun σ => ((z i).val • S (a i) σ) f
  let G := fun σ => g f hf (row b j S (fun _ => z i) (a i) σ)
  have hX : Continuous X := Signal.continuous_field ..
  have hY : Continuous Y := (continuous_eval_const f).comp ((lattice_scaled hS (fun _ => z i)).continuous _)
  have hG : Measurable G := (measurable_of_finite _).comp (measurable_row hS b j (fun _ => z i) _)
  have h₁ := (hX.sub hY).abs.integrable_of_hasCompactSupport
    (μ := (ν i).toMeasure) (.of_compactSpace _)
  have h₂ := integrable_cost (ν i).toMeasure hY.measurable hG
  refine ⟨g f hf,(integral_mono (integrable_cost _ hX.measurable hG) (h₁.fun_add h₂)
    (fun σ => cost_step (X σ) (Y σ) (G σ))).trans_lt ?_⟩
  rw [integral_add h₁ h₂]
  exact (add_lt_add_of_le_of_lt hf' (hi' ⟨f,hf⟩)).trans_eq (add_halves d)

theorem finite (hS : IsRawField S)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    (hs : Infrared.Moving.Net D ν S z a) (hU : IsCompact U) (hu : U ⊆ D) (hn : noise.toMeasure ≪ volume)
    (m : ℕ) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in atTop,
      ∀ W : Sample U (a i) (z i) C m, ∀ q : (Fin m → ℝ) → ℝ, Gap.Report.Test q 1 →
        ∃ u : Row j → ℝ,
          (∫ σ, |W.value noise q σ - u (row b j S (fun _ => z i) (a i) σ)| ∂(ν i).toMeasure) ≤ d := by
  obtain ⟨e,he,hc⟩ := Recovery.Prediction.compare hn m hd
  filter_upwards [window hS h hb hs hU hu hC he] with j hj
  filter_upwards [hj] with i hi W q hq
  choose g hg using fun k => hi W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let G (r : Row j) (k : Fin m) := g k r
  have hm : Measurable (G ∘ row b j S (fun _ => z i) (a i)) :=
    (measurable_of_finite G).comp (measurable_row hS b j (fun _ => z i) _)
  exact ⟨Gap.Report.smooth noise q ∘ G,hc (ν i).toMeasure W.continuous.measurable hm hg _ hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Prediction

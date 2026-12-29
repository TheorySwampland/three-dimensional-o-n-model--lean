module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Read
import Mathlib.Tactic.Linarith

/-! A fixed magnetic product is approximated inside every common
finite window. First choose the frequency, then the accuracy of
the stationary markers at that frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Filter Reference Stress Meet.Reading
open Recovery.Letter
open Equator.Rigid (normalizedLaw)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

open Reference.Observation (word)

private theorem signs_mem {A : Type} [Fintype A] (W : Reader (A × Tag.Bits))
    (l : Fin n → Fin 2) (i : Fin n → Site) (μ : FieldLaw 2) :
    MemLp (signs W l i) 2 μ.toMeasure := by
  have hm : Measurable (signs W l i) := Finset.measurable_prod _ fun k _ =>
    (marker_measurable W (l k)).comp (Meet.Restart.measurable_shift (i k))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,signs,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => marker_le _ _ _)

theorem marker (s : Radial.System Q Δ) {ψ : RealTest} (_hψ : HasCompactSupport ⇑ψ)
    (l : Fin n → Fin 2) (i : Fin n → Site) (hi : Function.Injective i) (e : Tag.Gain)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {A : Type} [Fintype A] (W : Reader (A × Tag.Bits)), Marked Q W ψ e.val ξ τ →
    ∀ T : Finset Site, (∀ k, i k ∈ T) →
    ∃ g, lpNorm (value W T g - magnetic ψ l i) 2 (normalizedLaw Q).toMeasure < ε := by
  let u := probes ψ l i
  have h₀ := half_pos hε
  filter_upwards [self_mem_nhdsWithin,(low_frequency s u).eventually (gt_mem_nhds h₀)] with ξ hξ hx
  let c : ℝ := (e.val * ξ)⁻¹ ^ n
  have ht : Tendsto (fun τ : ℝ => ‖c‖ * Real.sqrt (2 * (n:ℝ) * τ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul (2 * (n:ℝ))).sqrt.const_mul ‖c‖
    simpa using hh
  filter_upwards [ht.eventually (gt_mem_nhds h₀)] with τ hτ
  intro A _ W hw T hT
  obtain ⟨g,hg⟩ := signs_table W l i hi T hT c
  have hm : MemLp (word ξ u) 2 (normalizedLaw Q).toMeasure :=
    MemLp.of_bound (Reference.Observation.continuous_word ξ u).aestronglyMeasurable _
      (.of_forall fun ω => Reference.Observation.bounded hξ u ω)
  refine ⟨g,?_⟩
  rw [hg,magnetic_eq]
  refine (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    ((signs_mem W l i (normalizedLaw Q)).const_smul c) hm (by norm_num)).trans_lt ?_
  refine (add_lt_add (b := ε/2) ?_ hx).trans_eq (add_halves ε)
  change lpNorm (c • signs W l i - word ξ (probes ψ l i)) 2 _ < _
  rw [← signal_eq e hξ ψ l i,← smul_sub,lpNorm_const_smul]
  exact (mul_le_mul_of_nonneg_left (signal_error s e W hw l i) (norm_nonneg c)).trans_lt hτ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end

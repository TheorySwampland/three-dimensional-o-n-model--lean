module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker

/-! A single marker in the observation box approximates the
translated magnetic test at the chosen frequency and accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Recovery.Letter
open Equator.Rigid (normalizedLaw)
open Reference.Observation (word)

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {ψ : RealTest} {ξ τ : ℝ}

theorem marker (s : Letter.Packet.Field.Radial.System Q Δ) (e : Tag.Gain) (hξ : 0 < ξ)
    (i : Site) {N : ℕ} (hi : i ∈ box N) (W : Reader (A × Tag.Bits))
    (hw : Marked Q W ψ e.val ξ τ) :
    let l : Fin 1 → Fin 2 := fun _ => 0
    let j : Fin 1 → Site := fun _ => i
    let u := Low.probes ψ l j
    ∃ f, lpNorm (mean W N f - Low.magnetic ψ l j) 2 (normalizedLaw Q).toMeasure ≤
      (e.val * ξ)⁻¹ * Real.sqrt (2*τ) +
        lpNorm (word ξ u - word 0 u) 2 (normalizedLaw Q).toMeasure := by
  intro l j u
  let c := (e.val * ξ)⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr (mul_pos e.pos hξ)).le
  obtain ⟨f,hf⟩ := Low.signs_table W l j (fun _ _ _ => Subsingleton.elim _ _) (box N)
    (fun _ => hi) c
  have hm : MemLp (word ξ u) 2 (normalizedLaw Q).toMeasure :=
    MemLp.of_bound (Reference.Observation.continuous_word ξ u).aestronglyMeasurable _
      (.of_forall fun ω => Reference.Observation.bounded hξ u ω)
  have hs : c • Low.signal e ξ ψ l j = word ξ u := by
    simpa only [pow_one] using Low.signal_eq e hξ ψ l j
  have herror :
      lpNorm (c • Low.signs W l j - word ξ u) 2 (normalizedLaw Q).toMeasure ≤
        c * Real.sqrt (2*τ) := by
    rw [← hs,← smul_sub,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_one,mul_one] using Low.signal_error s e W hw l j) hc
  refine ⟨f,?_⟩
  rw [← Low.value_box,hf,Low.magnetic_eq]
  exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
    ((Low.signs_mem W l j (normalizedLaw Q)).const_smul c) hm (by norm_num)).trans
      (add_le_add herror le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Terminal.Balance.Integral
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Letter
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest} {c : Spacing}
    {A : Type} [Fintype A] {L m N : ℕ} {b : Law A} {e : Tag.Gain} {freq H : ℝ}

private theorem compact_integrable {F : Ω → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The terminal discrepancy is bounded by the integrated centered
motions, the scalar multiple of the word, and the projected collar. -/
theorem terminal_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (hl : 1 ≤ L)
    (ht : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (hK : ∀ i, K i = K 0) (B : ℕ → Observable) (n : ℕ)
    (v : Word (A × Tag.Bits) N) (U : ↥(box N) → Observable)
    (hH : 0 < H) (haw : Pin H) (hB : Scalar (radius m L n) (B n))
    (hU : ∀ j, Continuous (U j)) :
    let P := source ν hS p c hψ b e freq hl
    let V := start ν S p c ψ b e freq L
    let Q := Gain.stages P m K n
    let τ (j : ↥(box N)) (σ : Ω) := StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val) σ
    |outside ν Q (velocity P K V n) (adjusted P K V B n) v| ≤
      (∑ j, |∫ σ, tail Q v j σ *
        (Flow.motion ν S p c ψ b e freq K L n j.val (τ j σ) (v j) -
          U j (τ j σ) * (Q.read σ j.val).mass (v j)) ∂ν.toMeasure|) +
      |∫ σ, (∑ j, (B n (τ j σ) + U j (τ j σ))) * Flow.word (Q.read σ) v ∂ν.toMeasure| +
      (box N).card * H * Gain.projected (radius m L n) (B n) := by
  intro P V Q τ
  let d₀ := (Fintype.card (A × Tag.Bits) : ℝ)⁻¹
  let F (j : ↥(box N)) (σ : Ω) := tail Q v j σ *
    (Flow.motion ν S p c ψ b e freq K L n j.val (τ j σ) (v j) -
      U j (τ j σ) * (Q.read σ j.val).mass (v j))
  let G (σ : Ω) := (∑ j, (B n (τ j σ) + U j (τ j σ))) * Flow.word (Q.read σ) v
  let J (σ : Ω) := ∑ j, B n (τ j σ) * (d₀ * tail Q v j σ)
  have hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a) :=
    Flow.entrance_continuous hS (Real.log (width L))
  have hq : ∀ i a, Continuous (fun σ => (Q.read σ i).mass a) :=
    Gain.stages_continuous P m K hp n
  have hv : ∀ i a, Continuous (fun σ => V σ i a) := start_continuous hS ht
  have hc (j : ↥(box N)) : Continuous (τ j) := continuous_shift _
  have hvel := velocity_continuous P K V hp hv n
  have hm (j : ↥(box N)) :
      Continuous (fun σ => Flow.motion ν S p c ψ b e freq K L n j.val (τ j σ) (v j)) := by
    have he :
        (fun σ => Flow.motion ν S p c ψ b e freq K L n j.val (τ j σ) (v j)) =
        fun σ => velocity P K V n σ j.val (v j) - velocity P K V n (τ j σ) 0 (v j) := by
      funext σ
      have hd : velocity P K V n σ j.val (v j) =
          velocity P K V n (τ j σ) 0 (v j) +
          Flow.motion ν S p c ψ b e freq K L n j.val (τ j σ) (v j) :=
        Flow.drive_motion hS K hK L n j.val σ (v j)
      linarith only [hd]
    rw [he]
    exact (hvel j.val (v j)).sub ((hvel 0 (v j)).comp (hc j))
  have hF (j : ↥(box N)) : Continuous (F j) :=
    (tail_continuous hq v j).mul ((hm j).sub (((hU j).comp (hc j)).mul (hq j.val (v j))))
  have hG : Continuous G :=
    (continuous_finsetSum _ fun j _ => (hB.continuous.comp (hc j)).add ((hU j).comp (hc j))).mul
      (continuous_finsetProd _ fun j _ => hq j.val (v j))
  have hJ : Continuous J := continuous_finsetSum _ fun j _ =>
    (hB.continuous.comp (hc j)).mul (continuous_const.mul (tail_continuous hq v j))
  have hiF : Integrable (fun σ => ∑ j, F j σ) ν.toMeasure :=
    compact_integrable (continuous_finsetSum _ fun j _ => hF j)
  have hiG : Integrable G ν.toMeasure := compact_integrable hG
  have hiJ : Integrable J ν.toMeasure := compact_integrable hJ
  have hiFG : Integrable (fun σ => (∑ j, F j σ) + G σ) ν.toMeasure := hiF.add hiG
  have he : outside ν Q (velocity P K V n) (adjusted P K V B n) v =
      (∑ j, ∫ σ, F j σ ∂ν.toMeasure) + (∫ σ, G σ ∂ν.toMeasure) - ∫ σ, J σ ∂ν.toMeasure := by
    calc
      _ = ∫ σ, (∑ j, F j σ) + G σ - J σ ∂ν.toMeasure :=
        integral_congr_ae (.of_forall fun σ => terminal_balance hS hψ hl K hK B n v U σ)
      _ = _ := by
        rw [integral_sub hiFG hiJ, integral_add hiF hiG,
          integral_finsetSum _ fun j _ => compact_integrable (hF j)]
  have hJbound : |∫ σ, J σ ∂ν.toMeasure| ≤ (box N).card * H * Gain.projected (radius m L n) (B n) :=
    terminal_collar_bound hν hS hψ hl K hH haw B n hB.continuous hB.support v
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)) hJbound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end

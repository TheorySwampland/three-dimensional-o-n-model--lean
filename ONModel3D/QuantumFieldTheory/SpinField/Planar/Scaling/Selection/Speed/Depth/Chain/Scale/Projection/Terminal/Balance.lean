module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Shape
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory
open Recovery.Letter
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest} {c : Spacing}
    {A : Type} [Fintype A] {L m N : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}

/-- A terminal word splits the discrepancy into centered motion,
a multiple of the full word, and the contribution of the uniform row. -/
theorem terminal_balance (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (hK : ∀ i, K i = K 0) (B : ℕ → Observable) (n : ℕ)
    (v : Word (A × Tag.Bits) N) (U : ↥(box N) → Observable) (σ : Ω) :
    let P := source ν hS p c hψ b e freq hl
    let V := start ν S p c ψ b e freq L
    let Q := Gain.stages P m K n
    let τ (j : ↥(box N)) := StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val) σ
    let d₀ := (Fintype.card (A × Tag.Bits) : ℝ)⁻¹
    (∑ j, tail Q v j σ * difference (radius m L n) (velocity P K V n) (adjusted P K V B n)
      σ j.val (v j)) =
      (∑ j, tail Q v j σ * (Flow.motion ν S p c ψ b e freq K L n j.val (τ j) (v j) -
        U j (τ j) * (Q.read σ j.val).mass (v j))) +
      (∑ j, (B n (τ j) + U j (τ j))) * Flow.word (Q.read σ) v -
      ∑ j, B n (τ j) * (d₀ * tail Q v j σ) := by
  intro P V Q τ d₀
  have hp (j : ↥(box N)) :
      tail Q v j σ * (Q.read σ j.val).mass (v j) = Flow.word (Q.read σ) v :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd :
      difference (radius m L n) (velocity P K V n) (adjusted P K V B n) σ j.val (v j) =
        Flow.motion ν S p c ψ b e freq K L n j.val (τ j) (v j) +
          B n (τ j) * ((Q.read σ j.val).mass (v j) - d₀) :=
    difference_motion hS hψ hl K hK B n σ j.val (v j)
  rw [hd, ← hp j]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end

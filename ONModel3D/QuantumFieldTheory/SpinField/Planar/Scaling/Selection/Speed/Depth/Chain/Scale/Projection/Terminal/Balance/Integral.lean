module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Terminal.Balance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory
open NonGaussian (betaChi)
open Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A : Type} [Fintype A] {l N : ℕ}

/-- A uniform signed row in a terminal derivative costs only the
scalar wall projection at one cell per letter of the word. -/
theorem collar_bound {H : ℝ} {P : Sensor A 0 l} {B : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l)
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) (v : Word A N) :
    |∫ σ, ∑ j, B (StatisticalMechanics.shift (Block.center 0 l j.val) σ) *
      ((Fintype.card A : ℝ)⁻¹ * tail P v j σ) ∂ν.toMeasure| ≤
      (box N).card * H * Gain.projected l B := by
  let j₀ : ↥(box N) := ⟨0, mem_box_norm.mpr (by simp)⟩
  let _ : Nonempty A := ⟨v j₀⟩
  have hcard : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let d₀ := (Fintype.card A : ℝ)⁻¹
  let W := gibbsAverage (box (l-1)) B
  let Y (σ : Ω) (_ : A) := B σ * d₀
  let Z (σ : Ω) (_ : A) := W σ * d₀
  have hy (a : A) : Continuous (fun σ => Y σ a) := hB.mul continuous_const
  have hW : Continuous W := Recovery.Layer.Match.continuous_wall betaChi _ hB
  have hz (a : A) : Continuous (fun σ => Z σ a) := hW.mul continuous_const
  have hWs : DependsOn W (box l : Set Site) :=
    (wall_dependsOn hl hB.measurable hloc).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hzs (a : A) : DependsOn (fun σ => Z σ a) (box l : Set Site) :=
    fun _ _ he => congrArg (· * d₀) (hWs he)
  have hwall : Gain.Private.wall l Y = Z := by
    funext σ a
    exact integral_mul_const _ _
  have hsize : Gain.size l Z = Gain.projected l B := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change (∑ _ : A, |W σ * d₀|) = |W σ|
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hcard.le)]
    change (Fintype.card A : ℝ) * (|W σ| * (Fintype.card A : ℝ)⁻¹) = |W σ|
    rw [mul_left_comm, mul_inv_cancel₀ hcard.ne', mul_one]
  have he := terminal_exchange hν hp v hy
  rw [hwall] at he
  have hread :
      (∫ σ, ∑ j, tail P v j σ * Y (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)
        ∂ν.toMeasure) =
      ∫ σ, ∑ j, B (StatisticalMechanics.shift (Block.center 0 l j.val) σ) *
        (d₀ * tail P v j σ) ∂ν.toMeasure := by
    refine integral_congr_ae (.of_forall fun σ => Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [Y]
    ring
  rw [← hread, ← he, ← hsize]
  exact terminal_bound hν hH haw hz hzs P hp v

variable {S : LatticeFamily} {p ψ : RealTest} {c : Spacing}
    {L m : ℕ} {b : Law A} {e : Tag.Gain} {freq H : ℝ}

theorem terminal_collar_bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
    (hH : 0 < H) (haw : Pin H) (B : ℕ → Observable) (n : ℕ)
    (hB : Continuous (B n)) (hloc : DependsOn (B n) (box (radius m L n) : Set Site))
    (v : Word (A × Tag.Bits) N) :
    let P := source ν hS p c hψ b e freq hl
    let Q := Gain.stages P m K n
    let d₀ := (Fintype.card (A × Tag.Bits) : ℝ)⁻¹
    |∫ σ, ∑ j, B n (StatisticalMechanics.shift (Block.center 0 (radius m L n) j.val) σ) *
      (d₀ * tail Q v j σ) ∂ν.toMeasure| ≤
      (box N).card * H * Gain.projected (radius m L n) (B n) := by
  intro P Q d₀
  have hp (i : Site) (a : A × Tag.Bits) : Continuous (fun σ => (P.read σ i).mass a) :=
    Flow.entrance_continuous hS (Real.log (width L)) i a
  exact collar_bound hν hH haw (radius_pos hl m n) (Gain.stages_continuous P m K hp n) hB hloc v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end

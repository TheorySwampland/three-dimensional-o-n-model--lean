module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Support
import Mathlib.Tactic.Linarith

/-! The actual time derivative at an integer-width entrance is
localized, has zero sum and respects signed color permutations.
These properties persist after the radial subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (combine one child)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed (Observable shift_dependsOn)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {c : Spacing} {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {L m n : ℕ} {b : Law A} {e : Tag.Gain} {freq : ℝ}
open Gain (stages Tangent)

structure Scalar (l : ℕ) (B : Observable) : Prop where
  continuous : Continuous B
  support : DependsOn B (box l : Set Site)
  invariant : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, B (rotateConfig U σ) = B σ

def start (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (c : Spacing) (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ) (L : ℕ) :=
  Flow.rate ν S p c ψ b e freq (Real.log (width L))

theorem start_continuous (hS : IsRawField S)
    (hx : 0 < probeNorm ν S p (Speed.spacing (Real.log (width L))))
    (i : Site) (a : A × Tag.Bits) :
    Continuous (fun σ => start ν S p c ψ b e freq L σ i a) := by
  have hc : Continuous (fun σ : Ω => (Real.log (width L:ℝ),σ)) :=
    continuous_const.prodMk continuous_id
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  exact (Flow.regular (d := c) (ψ := ψ) (b := b) (e := e) (freq := freq)
    hS hx σ i a).2.1.comp hc.continuousAt

theorem rounded_width (L : ℕ) :
    roundedRadius (Real.exp (Real.log (width L))) = L := by
  rw [Real.exp_log (Nat.cast_pos.mpr (width_pos L)),roundedRadius]
  have h₁ := Nat.floor_le (show (0:ℝ) ≤ (width L:ℝ)/2 by positivity)
  have h₂ := Nat.lt_floor_add_one ((width L:ℝ)/2)
  have h₃ : (width L:ℝ) = 2*(L:ℝ)+1 := by unfold width; push_cast; rfl
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hu : (⌊(width L:ℝ)/2⌋₊:ℝ)+1 ≤ L := by exact_mod_cast h
    linarith only [hu,h₂,h₃]
  · have hu : (L:ℝ)+1 ≤ ⌊(width L:ℝ)/2⌋₊ := by exact_mod_cast h
    linarith only [hu,h₁,h₃]

theorem start_support (hS : IsRawField S) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (hl : 1 ≤ L) (hy : 4*(width m:ℝ)^n ≤ (width L:ℝ))
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits)) (a : A × Tag.Bits) :
    let P := source ν hS p c hψ b e freq hl
    let V := start ν S p c ψ b e freq L
    DependsOn (fun σ => ((stages P m K n).read σ 0).mass a) (box (radius m L n) : Set Site) ∧
    DependsOn (fun σ => velocity P K V n σ 0 a) (box (radius m L n) : Set Site) := by
  intro P V
  let t := Real.log (width L)
  have ht : 4*(width m:ℝ)^n ≤ Real.exp t :=
    hy.trans_eq (Real.exp_log (Nat.cast_pos.mpr (width_pos _))).symm
  have hh (i : Site) (hi : i ∈ box (radius m 0 n)) :
      DependsOn (fun σ => Flow.signal ν S p c ψ t σ i) (box (radius m L n) : Set Site) ∧
      DependsOn (fun σ => Flow.tangent ν S p c ψ t σ i) (box (radius m L n) : Set Site) := by
    constructor
    · intro σ τ hστ
      funext j
      apply input_descendant hS hψ ht hi c j
      rwa [show roundedRadius (Real.exp t) = L from rounded_width L]
    · intro σ τ hστ
      funext j
      apply velocity_descendant hS hψ ht hi c j
      rwa [show roundedRadius (Real.exp t) = L from rounded_width L]
  simp_rw [stages_read]
  refine Flow.support_origin K P.read V n ?_ ?_ a
  · intro i hi a σ τ hστ
    exact congrArg (fun y => (e.response b b freq y).mass a) ((hh i hi).1 hστ)
  · intro i hi a σ τ hστ
    change Flow.rate ν S p c ψ b e freq t σ i a = Flow.rate ν S p c ψ b e freq t τ i a
    exact congrArg₂ (fun y z => fderiv ℝ (fun w => (e.response b b freq w).mass a) y z)
      ((hh i hi).1 hστ) ((hh i hi).2 hστ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end

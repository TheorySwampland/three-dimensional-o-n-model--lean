module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Translation.Mesh
import Mathlib.Tactic.Linarith

/-! At an odd lattice width the moving two-bit entrance is an
actual repeated local sensor. Its evolved rows are exactly the
conditional probabilities used to compute the moving derivative. -/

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

def source (ν : ProbabilityMeasure Ω) (hS : IsRawField S) (p : RealTest) (c : Spacing)
    (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0) (b : Law A) (e : Tag.Gain)
    (freq : ℝ) (hl : 1 ≤ L) : Sensor (A × Tag.Bits) 0 L where
  read := Flow.entrance ν S p c ψ b e freq (Real.log (width L))
  measurable i a := (Flow.entrance_continuous hS _ i a).measurable
  support i a σ τ hστ := by
    have hx : Real.exp (Real.log (width L)) ≤ 4*(L:ℝ) := by
      rw [Real.exp_log (Nat.cast_pos.mpr (width_pos _))]
      exact_mod_cast (show width L ≤ 4*L by unfold width; omega)
    have he : Flow.signal ν S p c ψ (Real.log (width L)) σ i =
        Flow.signal ν S p c ψ (Real.log (width L)) τ i := by
      funext j
      rw [Flow.signal,Flow.signal,input_shifted_mesh hS,input_shifted_mesh hS]
      exact (shift_dependsOn (input_support hS hψ hx c j) (Block.center 0 L i)) hστ
    exact congrArg (fun y => (e.response b b freq y).mass a) he

theorem source_repeated (ν : ProbabilityMeasure Ω) (hS : IsRawField S)
    (p : RealTest) (c : Spacing) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (b : Law A) (e : Tag.Gain) (freq : ℝ) (hl : 1 ≤ L) :
    Repeated L (source ν hS p c hψ b e freq hl).read := by
  intro σ i
  have he (τ : Ω) : StatisticalMechanics.shift (Block.center 0 L 0) τ = τ := by
    funext j
    simp only [StatisticalMechanics.shift,Block.center,smul_zero,zero_add]
  refine congrArg (e.response b b freq) (funext fun j => ?_)
  simp only [Flow.signal,input_shifted_mesh hS,he]

theorem stages_read (P : Sensor A 0 L) (K : Site → Word A m → Law A) (n : ℕ) (σ : Ω) :
    (Gain.stages P m K n).read σ = (Tree.push K)^[n] (P.read σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

theorem stages_repeated {P : Sensor A 0 L} {K : Site → Word A m → Law A}
    (hp : Repeated L P.read) (hK : ∀ i, K i = K 0) (n : ℕ) :
    Repeated (radius m L n) (Gain.stages P m K n).read := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.push hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end

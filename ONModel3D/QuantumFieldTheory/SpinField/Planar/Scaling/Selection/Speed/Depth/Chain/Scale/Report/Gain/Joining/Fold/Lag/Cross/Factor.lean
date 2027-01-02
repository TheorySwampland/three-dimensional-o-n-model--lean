module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Room
import Mathlib.Tactic.Ring

/-! Separate the common scalar normalization and lift the marked test to the exact parent box. The smaller insertion and the original list of marks use the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent late_high late_stage)
open Relay
open Actual.Ancestor.Insert (pair)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {W : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}
    {u : List Signal.Mark} {ζ : ℝ} {o d : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def factor (ζ : ℝ) (a : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (u : List Signal.Mark) (x : X) :=
  C (ζ^u.length) * Lag.normalize (Lag.Panel.scaled ζ a) U s j u x

theorem scalar {S : Finset Site} (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X)
    (f : (↥S → A) → ℝ) (g : (↥S → A) → Direction) (c : ℝ) :
    pair (Lag.read U s j x) (fun y => c * f y) g =
      C c * pair (Lag.read U s j x) f g := by
  have he (a : (↥S → A) → Direction) :
      Lag.read U s j x (fun z => C c * a z) = C c * Lag.read U s j x a := by
    rw [Lag.read,Lag.read,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [pair,map_mul]
  simp_rw [mul_left_comm (g _) (C c)]
  rw [he,he]
  ring

omit [Fintype A] in
theorem test_scaled (hs : sites j u ⊆ box d) (lab : Fin 2 → A → ℝ) (ζ : ℝ) :
    Raw.test j u (Lag.Panel.scaled ζ lab) hs =
      fun a => ζ^u.length * Raw.test j u lab hs a :=
  funext (Raw.scale hs lab ζ)

variable [Nonempty A]

theorem result_test (hU : Baseline U s (-((j-1:ℕ):ℤ)))
    (hc : Consistent U s (-((j-1:ℕ):ℤ)))
    (hs : sites j u ⊆ box d) (hv : (j-1)^2 ≤ d)
    (lab : Fin 2 → A → ℝ) (ζ : ℝ) (x y : X)
    (V : X → X → Word A ((j-1)^2) → Direction) :
    insertMarked (Lag.Panel.scaled ζ lab) U s (j-1) u V x y =
      factor ζ lab U s (j-1) u x * target U s (j-1) x (V x y) hv (Raw.test j u lab hs) := by
  have he := Raw.transfer (S := box d) (T := sites (j-1) u) hU hc x
    (Potential.Posterior.crop hv (V x y)) (V x y ∘ core (j-1) u)
    (C ∘ Raw.test j u lab hs) (product (j-1) u lab) 1
    (fun _ => rfl) (fun _ => (mul_one _).symm)
  rw [Relay.center_read,one_mul] at he
  change target U s (j-1) x (V x y) hv (Raw.test j u lab hs) =
    pair (Lag.read U s (j-1) x) (product (j-1) u lab) (V x y ∘ core (j-1) u) at he
  have hl : product (j-1) u (Lag.Panel.scaled ζ lab) =
      fun a => ζ^u.length * product (j-1) u lab a :=
    funext (Lag.Panel.scaled_product ζ lab u (j-1))
  rw [insertMarked,hl,scalar,he,factor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end

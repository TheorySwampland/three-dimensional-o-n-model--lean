module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine physical temporal decay with the same reverse update used in the exterior comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Filter MeasureTheory NonGaussian Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Meet.Reading (positive)
open Meet.Taylor (table)
open Update (Layers)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m M t k r J a L : ℕ} {η ε κ B D C c : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p : ℕ → ℕ → Letters A} {l : Filter ℕ} {R : ℕ → ℕ}

variable {q : ℕ → Letters A} (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    {H : ℕ → ℕ → Layers A} {G : ℕ → Word A M → Direction}

local notation "W₁" => fun i => Marginal.weight (H i) (combine M m)
local notation "μ" => fun i => table (q i) (positive (hq i) hκ) (box M)

theorem temporal (h : Decay.Uniform ν η L k r J a C c)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m) (he : ε ≤ η)
    (hw : ∀ i < t, Temporal.Realized ν hc (q i) ε L (t-i))
    (ht : ∀ i < t, K.push (q i) = q (i+1)) (hM : t ≤ M) (h₄ : 4 ≤ M)
    (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hW : ∀ i < t, BoundedJet (table (q i) (positive (hq i) hκ) (box (combine M m)))
      k J B (W₁ i))
    (h₀ : BoundedJet (μ 0) k J D (G 0))
    (hu : ∀ i < t, G (i+1) = nextTest hc (positive (hq i) hκ) (H i) (G i)) :
    ∀ i ≤ t,
      let P := C*(1+M)^a*B^a*D
      BoundedJet (μ i) k r P (G i) ∧
        BoundedJet (μ i) k r (P*exp (-(c*i)))
          (fun x => G i x - average univ (μ i).mass (G i)) :=
  h hc hκ hq ho hm he hw ht hM h₄ hB hD W₁ G
    (fun i _ => Marginal.weight_one (H i) _) hW h₀ hu

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Definition

/-! The homogeneous charge weight agrees with the one produced by
the first layer of the angular observations. Its mass is the
untwisted partition multiplied by the gain factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap action uniform side torusGain)
open Moderate.Coupling (Distinct)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M : ℕ}

variable [NeZero n] [NeZero M] (hβ : 0 < β) (hd : Distinct a b c d)

theorem gain_eq (hij : i ≠ j) (s : Edge n M → ℝ) :
    Tilted.gain (graph hβ hd n M) s = torusGain β (prismMap n M) i j s := by
  rw [torusGain, Large.Plane.action_eq]
  exact Five.Exchange.same_gain (fun _ => hβ.le) hd.ab hij Prod.fst
    (Large.target (prismMap n M)) s

theorem weight_eq (t : ℝ) :
    let G := graph hβ hd n M
    Trace.weight β (prismMap n M) a b t =
      (fun σ => Tilted.bias G (fun e => t * uniform e) σ * (Real.exp (G.H σ) : ℂ)) := by
  dsimp only
  rw [H_eq]
  rfl

theorem Z_eq (t : ℝ) :
    let G := graph hβ hd n M
    Trace.Z β (prismMap n M) a b t = partition G.H * Tilted.mass G (fun e => t * uniform e) := by
  dsimp only
  rw [Trace.Z, weight_eq hβ hd t, Tilted.weighted_partition, Complex.ofReal_re]

theorem inserts (hn : Even n) (t : ℝ) (e : Edge n M) :
    let G := graph hβ hd n M
    Trace.Inserts (G.u e) (G.v e)
      (fun σ => Tilted.bias G (fun a => t * uniform a) σ * (Real.exp (G.H σ) : ℂ))
      (partition G.H * Tilted.mass G (fun a => t * uniform a)) := by
  dsimp only
  rw [← weight_eq, ← Z_eq]
  exact Trace.inserts a b β t hn _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Prism
end

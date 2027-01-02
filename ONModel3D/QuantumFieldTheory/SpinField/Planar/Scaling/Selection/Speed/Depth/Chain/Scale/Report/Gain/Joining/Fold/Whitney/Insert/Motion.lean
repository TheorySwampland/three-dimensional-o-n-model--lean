module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Compose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recenter the lower argument and the derivative simultaneously. The coordinate starts on the true measured visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1400000

open Filter Asymptotics Finset Meet WordJet PowerSeries
open Selection.Path.Series (Family)
open Selection.Path.Move (Agree)
open Selection.Path.Secant (derivative)
open Meet.Green (Controlled)
open Lag.Recenter (Span row positive window_radius)
open scoped Classical Topology


open Meet.Trajectory (layer Growth)
open Meet.Resolvent (Sequence)
open Selection.Path (origin)
open Selection.Path.Move (Translates)
open Lag.Recenter (Follows row_zero)

variable {σ : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Filter σ} {g : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s t j : σ → ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {δ : ℕ → X} {y z : σ → X}

theorem derivative_control (h : Span f g w b s j) (hw : PositiveScale g w)
    (hr : Growth g (fun n => layer (R n))) (ht : Tendsto t f g) :
    Controlled f (Lag.Recenter.radius (w ∘ s)) (derivative (row R t j)) := by
  have hh := Lag.Panel.growth_derivative (Lag.Ordinary.argument_growth hr)
  have hr' : Growth f (fun u i => (Lag.Ordinary.argument R (t u) i).derivSeries) := by
    intro n ε hε
    obtain ⟨C,hC,h⟩ := hh n ε hε
    exact ⟨C,hC,ht.eventually h⟩
  refine hr'.moving (i := fun u => -(j u:ℤ)) (positive (h.scale hw))
    (by positivity : (0:ℝ) ≤ 2*(b+2:ℝ)) ?_
  filter_upwards [h.length hw] with u hu
  rw [Int.natAbs_neg,Int.natAbs_natCast,window_radius]
  linarith only [hu,Nat.cast_nonneg (α := ℝ) b]

variable (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : g ≤ atTop)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[g] w)
    (hR : Meet.Trajectory.Growth g (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows g w J R v)
    (hd : δ =O[g] w) (hv : BoundedCoeff g v)
    (hbase : ∀ n, origin (v n) = δ n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) g (𝓝 0))
    (htr : Translates g w δ v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr

theorem arguments (h : Span f g w b s j) (hy : y =O[f] (w ∘ s)) :
    Agree f (w ∘ s) (fun k => jet (row R s j) k ((δ ∘ s)+y))
      (fun k => (fun u => δ (s u-j u)) + jet (row R (fun u => s u+1) j) k y) :=
  Lag.Recenter.iterate hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Radius
import Mathlib.Tactic.Ring

/-! Evaluate the raw posterior at one child against a bounded template. Its parent radius, every reciprocal, and every integer site are kept exact. -/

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

theorem previous_scale (hj : 1 ≤ j) (hF : F.period = width m)
    (hd : Layout.level F.ratio r i = Axis.scale F d j) :
    Restore.Terminal.parent m (Layout.level F.ratio r i) = Axis.scale F d (j-1) ∧
    (Layout.level F.ratio r i).val = width m * (Axis.scale F d (j-1)).val := by
  have hv := Band.earlier_scale F d (j-1)
  rw [Nat.sub_add_cancel hj,hF,← hd] at hv
  refine ⟨Subtype.ext ?_,hv⟩
  change (Layout.level F.ratio r i).val / (width m:ℝ) = _
  rw [hv,mul_div_cancel_left₀ _ (by rw [← hF]; exact F.period_pos.ne')]

variable [Nonempty A] {c : ↥(box m)} {p₀ : Spacing}

theorem parent (h : Layout.Context Q N j B n c.val R ρ F b ε r) (hi : i ≤ n)
    (hp : ‖c.val‖ ≤ width m) (hj : 1 ≤ j) (z : κ) (w : (b.outer z).support)
    (lab : Fin 2 → A → ℝ) (ζ : ℝ)
    (hU : Baseline U s (-(j:ℤ))) (hcons : Consistent U s (-(j:ℤ))) (x : X)
    (V : Word A (j^2) → Direction) (hQ : Meet.Mixing.Interior Q)
    (hu : j^2 ≤ Layout.size m j)
    (e : Restore.Terminal.parent m (Layout.level F.ratio r i) = p₀)
    (hs : sites j (Raw.code b.unit p₀ w.val.val) ⊆ box (Layout.size m j)) :
    let u := Raw.code b.unit p₀ w.val.val
    let T := table hU (Layout.domain m j) x
    T.law (Compare.coarse h hi z w hp (Lag.Panel.scaled ζ lab) U s x * Record.original h T V) =
      factor ζ lab U s (j-1) u x *
        source hQ U s j x V hu (Raw.test j u lab hs) c := by
  subst p₀
  intro u T
  have hh := Raw.parent h hi hp hj z w (Lag.Panel.scaled ζ lab) hU hcons x V
    (Relative.Certificate.accessible h) (Layout.size m j) (Raw.room h) hs
  let f := Raw.test j u lab hs
  let G := fun y => (Potential.Posterior.channel hQ (Layout.size m j) y).mean f
  refine hh.trans ?_
  change Lag.normalize (Lag.Panel.scaled ζ lab) U s (j-1) u x *
    pair (Lag.read U s j x)
      (fun y => (Potential.Posterior.channel hQ (Layout.size m j) y).mean
        (Raw.test j u (Lag.Panel.scaled ζ lab) hs))
      (V ∘ place hu c) = _
  rw [test_scaled]
  simp_rw [UniqueCFT.Report.Law.mean_const_mul]
  rw [scalar]
  change _ * (C (ζ ^ u.length) * pair (Lag.read U s j x) G (V ∘ place hu c)) =
    factor ζ lab U s (j-1) u x * pair (Lag.read U s j x) G (V ∘ place hu c)
  rw [factor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end

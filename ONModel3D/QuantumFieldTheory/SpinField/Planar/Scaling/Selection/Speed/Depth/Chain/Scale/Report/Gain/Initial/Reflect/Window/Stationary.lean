module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Standing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Result

/-! Both inputs to the first distance improvement, for two moving chains or one stationary chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Window

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log sqrt)
open Shape (Physics Request Stock)
open Reflect.Source (Meter Known Evidence History Archive Claim)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {a b m h r₀ B J k n i : ℕ} {K : Channel (width h) A} {hk : Meet.Mixing.Interior K}
    {L σ C D E c η κ α y u ε U V W : ℝ} {j : ℤ} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ} {x : Test w L} {P : Physics} {s : Request P B y u ε}
    {p q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}
    {r : Tier.Route A (Word A h)} {z : ℕ → Letters A} {G : ℕ → ∀ j, Word A j → ℝ}

theorem moving_window (X : Lane P β hk l w m p f) (Y : Lane P β hk l w m q g)
    (hw : PositiveScale l w) (hh : 1 ≤ h) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a)
    (hA : Archive P.ν r η κ 1 1)
    (hp : Opening.Moving P.ν r η κ (β Trace.half) l w m p)
    (hq : Opening.Moving P.ν r η κ (β Trace.half) l w m q)
    (hs : Feedback.NearBound l w m p q (Spin.Drive.family β f) (Spin.Drive.family β g)) :
    Opening.Access P.ν r η κ 1 1 (β Trace.half) l w m p q ∧ ThinWindow l w m p q :=
  ⟨Opening.moving hp hq,thin_window X Y hw hh h₀ hA (Opening.moving hp hq) hs⟩

theorem stationary_window (Y : Lane P β hk l w m q g) (hw : PositiveScale l w)
    (hh : 1 ≤ h) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a) (hκ : 0 < κ)
    (hr : r.kernel = Meet.Terminal.rule hk 0) (hA : Archive P.ν r η κ α D)
    (hp : Standing β K r κ α D l w m z G)
    (hq : Opening.Moving P.ν r η κ (β Trace.half) l w m q)
    (hs : Feedback.NearBound l w m (fun i _ => z i) q
      (Spin.Drive.family β (fun i _ => G i)) (Spin.Drive.family β g)) :
    Opening.Access P.ν r η κ α D (β Trace.half) l w m (fun i _ => z i) q ∧
      ThinWindow l w m (fun i _ => z i) q := by
  obtain ⟨X⟩ := hp.lane P hk hκ
  have ha := hp.access (P := P) hk hr hq
  exact ⟨ha,thin_window X Y hw hh h₀ hA ha hs⟩

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

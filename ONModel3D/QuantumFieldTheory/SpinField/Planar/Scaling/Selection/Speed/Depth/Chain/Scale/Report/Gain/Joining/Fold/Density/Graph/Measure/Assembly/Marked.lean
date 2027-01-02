module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Assembly.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Assembly.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Value

/-! The occurrence-level identification is exact on the common lattice. A registered observation may belong to a shorter terminal prefix of the measured arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Assembly

open Critical Finset Reference TreeJet WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open QFTInfra.Foundation (Point radius)
open Relay.Layout (Context level domain mark Readout)
open Relay.Trace.Dilate (layer)
open Reconcile
open Lag.Puncture (original)
open Network.Flow.Mark (Book)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {R ρ r : Spacing}
    {m N j B n k s l P C n₀ J : ℕ} {c : Site}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {σ δ ε H D D₀ : ℝ}
    {h : Context K N J B n c R ρ F b ε r}
    {f : ℕ → Readout A Direction m N J ρ} {Q : Model (↥(domain m J) → A)}

open Survey (Index)

theorem Known.at_mark (hk : Known h f lab U s j k x Q D H)
    (hn : n₀ ≤ n) (z : Location.Index b n₀) {a : Signal.Mark}
    (ha : a = mark c b.unit (Relay.Layout.level F.ratio r z.index) z.point z.color)
    (hv : a.1 ∈ domain m J) :
    Nonempty (Terminal.Observation K N J k Q D H (Domain.region ρ a)
      (fun y => original lab U s j x a (y ⟨a.1,hv⟩))
      (Endpoint.measured h f z.index z.point z.color)) := by
  subst a
  exact hk ⟨z.index,z.valid.trans hn,z.point,z.bound,z.member,z.color⟩ hv

variable {v w : List Signal.Mark} {ι α : Type}

def Known.observation (hk : Known h f lab U s j k x Q D H)
    (hn : n₀ ≤ n) (a : ι → Location.Index b n₀) (e : Index w ⊕ ι ⊕ α ≃ Index v)
    (he : ∀ i, v.get (front e i) =
      mark c b.unit (Relay.Layout.level F.ratio r (a i).index) (a i).point (a i).color)
    (hv : ∀ i : Index v, (v.get i).1 ∈ domain m J) (i : ι) :
    Terminal.Observation K N J k Q D H (Domain.region ρ (v.get (front e i)))
      (Reconcile.Mixed.raw hv lab U s j x (front e i))
      (Endpoint.measured h f (a i).index (a i).point (a i).color) :=
  Classical.choice (hk.at_mark hn (a i) (he i) (hv _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Assembly
end

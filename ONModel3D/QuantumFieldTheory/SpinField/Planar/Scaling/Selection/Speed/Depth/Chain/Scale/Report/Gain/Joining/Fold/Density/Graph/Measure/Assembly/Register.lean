module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Level

/-! Return a registered label to the physical center of the arm. The dilated reading and the original reading use the same coefficient series at the old depth. -/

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

omit [Fintype κ] in
theorem divisor (hc : 1 ≤ C) (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (d : ℕ) :
    Relay.Positive.divisor lab (U ∘ layer C) s (-((C*j:ℕ):ℤ)) x d =
      Relay.Positive.divisor lab U s (-(j:ℤ)) x d := by
  unfold Relay.Positive.divisor
  refine congrArg (fun z => Lag.reciprocal z x) ?_
  funext t
  simp only [Profile.test,Function.comp_apply,Relay.Trace.Dilate.exact_layer hc]

def Known (h : Context K N J B n c R ρ F b ε r)
    (f : ℕ → Readout A Direction m N J ρ) (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j k : ℕ) (x : X) (Q : Model (↥(domain m J) → A)) (D H : ℝ) : Prop :=
  ∀ z : Location.Index b n,
    let a := mark c b.unit (Relay.Layout.level F.ratio r z.index) z.point z.color
    ∀ ha : a.1 ∈ domain m J,
      Nonempty (Terminal.Observation K N J k Q D H (Domain.region ρ a)
        (fun y => original lab U s j x a (y ⟨a.1,ha⟩))
        (Endpoint.measured h f z.index z.point z.color))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4800 in
theorem known (hc : 1 ≤ C) (hJ : J = C*j)
    (ho : ∀ i, ∀ hi : i ≤ n, ∃ g,
      Relay.Trace.Marker.Terminal h hi Q lab (U ∘ layer C) s x k σ δ D₀ H D g (f i)) :
    Known h f lab U s j k x Q D H := by
  intro z a ha
  let he := (h.plan.zone z.index z.valid).foot z.bound
  have hh : (↑(Layout.outer m (J^N) (Layout.diameter ρ a) a.1) : Set Site) ⊆
      Domain.region ρ a := fun _ hx => he.room.limit hx
  obtain ⟨g,hg⟩ := ho z.index z.valid
  have hp := hg.fine z.bound z.member z.color
  dsimp only at hp
  have hd : Relay.Positive.divisor lab (U ∘ layer C) s (-(J:ℤ)) x a.2.1 =
      Relay.Positive.divisor lab U s (-(j:ℤ)) x a.2.1 := by
    rw [hJ]
    exact divisor hc ..
  rw [hd] at hp
  refine ⟨⟨_,(he.sensor h.interior).mono hh le_rfl,⟨a.1,ha⟩,
    original lab U s j x a,f z.index a,
    hp.mono hh le_rfl le_rfl,?_,(Endpoint.measured_at h f z.valid _ z.bound _).symm⟩⟩
  funext y
  exact Expense.point_report ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Assembly
end

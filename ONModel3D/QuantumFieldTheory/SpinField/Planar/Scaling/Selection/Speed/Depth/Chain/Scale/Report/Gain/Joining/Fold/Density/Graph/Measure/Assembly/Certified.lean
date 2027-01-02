module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Assembly.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Certified

/-! Extract the fine rows of the measured arm at every registered point. All labels are read on the original observation of the dilated layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate


open Critical Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context)
open scoped Classical

set_option maxRecDepth 6144
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N J j B n L n₀ D C l k s : ℕ} {R ρ r : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ A₀ C₀ b₀ ε G Z D₀ σ β H A₂ M : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {p : Site} {a : Fund ν b D₀ A₀ C₀ b₀ B} {t : Budget a.u k l 2 σ}
    {e : OrthonormalBasis κ ℝ (low Λ b.base w)}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {h : Context K N J B n p R ρ F b ε r} {α : Sensor A 0 L}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {Q : TreeJet.Model (↥(Layout.domain m J) → A)}
    {lab : Fin 2 → A → ℝ} {x : X} {hl : j^2 ≤ J^2} {hj : 1 ≤ J}

omit [Nonempty A] in
theorem Certified.known
    (c : Certified a t hν h α e Q lab U V s j hl x C D n₀ θ Z G β H A₂ M hj)
    (hc : 1 ≤ C) (hJ : J = C*j) :
    Density.Graph.Measure.Assembly.Known h c.f₁ lab U s j k x Q A₂ H := by
  refine Density.Graph.Measure.Assembly.known (σ := σ) (δ := Layout.precision (Live.half a).u)
    (D₀ := D₀) hc hJ ?_
  intro i hi
  obtain ⟨u,hu,_⟩ := c.row i hi
  exact ⟨u.child,hu ▸ u.measured⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end

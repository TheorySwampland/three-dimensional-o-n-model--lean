module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Curve

/-! Use the same analytic lift and insertion field on every direction of the stationary set, including the constant direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}


open Acceleration.Start.Realization.Probe (vector velocity analytic_vector vector_line)
open Experiment (Direction)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι' : Type} [Fintype ι']
    (dc : E →L[ℝ] (Fin r → ℝ)) (π : (ι' → ℝ) → E)
    {B : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {hμ : μ.val ≤ 1/10}

local notation "V₁" => Direction (fun z i => g i (dc z)) π
local notation "Γ" => dc ∘ π
local notation "γ" => (fun v : V₁ => fun t : ℝ => (Γ) (t • v.val))

variable {t J V}

theorem OnArc.atWidth {γ₀ : ℝ → Fin r → ℝ} (h : OnArc.{uΞ} t J V g μ hμ x γ₀) :
    OnArc.{uΞ} t (J.atWidth t.result.solution.steady μ hμ) V g μ hμ x γ₀ := by
  exact h

theorem ray
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0)
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    (hb : AnalyticAt ℝ B 0)
    (hs : ∀ c : ℝ → Fin r → ℝ, c 0 = 0 → AnalyticAt ℝ c 0 → OnArc.{uΞ} t J V g μ hμ x c) :
    Nonempty V₁ ∧
      (x ∘ (Γ)) 0 = t.frame.slice t.gain.sheet μ.width ∧ AnalyticAt ℝ (x ∘ (Γ)) 0 ∧
      AnalyticAt ℝ (vector B (Γ)) 0 ∧
      ∀ v : V₁, (γ v) 0 = 0 ∧ AnalyticAt ℝ (γ v) 0 ∧
        (∀ᶠ z : ℝ in 𝓝 0, (fun i => g i (γ v z)) = 0) ∧
        OnArc.{uΞ} t J V g μ hμ x (γ v) ∧
        (fun z : ℝ => vector B (Γ) (z • v.val) v.val) =ᶠ[𝓝 0] velocity B (γ v) := by
  have hdc : AnalyticAt ℝ (Γ) 0 := (dc.analyticAt _).comp hπ
  have he : (Γ) 0 = 0 := by rw [Function.comp_apply,hz,map_zero]
  have hzero : (fun i => g i 0) = 0 := funext (hi.zero fun i => by
    rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,a.experiment.zero,Complex.ofReal_zero])
  refine ⟨⟨⟨0,by simp,Filter.Eventually.of_forall (fun z => ?_)⟩⟩,
    by rw [Function.comp_apply,he,h₀],hx.comp_of_eq hdc he,analytic_vector hb hdc he,?_⟩
  · simp only [smul_zero,hz,map_zero,hzero]
  intro v
  have hγ₀ : (γ v) 0 = 0 := by simp only [zero_smul,he]
  have hd : AnalyticAt ℝ (fun z : ℝ => z • v.val) 0 := analyticAt_id.smul analyticAt_const
  have ha : AnalyticAt ℝ (γ v) 0 := hdc.comp_of_eq hd (zero_smul _ _)
  exact ⟨hγ₀,ha,v.property.2,hs _ hγ₀ ha,vector_line hdc v.val⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

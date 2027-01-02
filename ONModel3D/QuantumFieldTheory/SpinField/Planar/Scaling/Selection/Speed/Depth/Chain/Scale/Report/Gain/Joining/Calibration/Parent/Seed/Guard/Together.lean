module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation

/-! The two receiver widths may be different. Both physical samples have the identical Gram inverse on the same stationary filter. -/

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


variable {t J V}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10} {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {L' p' d' u' : ℝ} {η' μ' : Wide} {hμ' : μ'.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q Δ p')]
    {t' : Grade.Template sp e q y r₀ r₁ L' β l c₀ d₀ price}
    {X' : Supply κ Q Δ p' d' u' η'}
    {J' : Transport t'.result.valid t'.result.bound t'.gain X'}
    {x' : (Fin r → ℝ) → Table.Map t'.frame.Tone}

local notation "D₁" => inverse (X.atWidth μ hμ) ∘ (J.move ∘ (x ∘ γ))
local notation "D₂" => inverse (X'.atWidth μ' hμ') ∘ (J'.move ∘ (x' ∘ γ))

set_option maxHeartbeats 2300000 in
theorem OnArc.together
    (h : OnArc.{uΞ} t J V g μ hμ x γ) (h' : OnArc.{uΞ} t' J' V g μ' hμ' x' γ)
    (hends : t.frame.ends = t'.frame.ends)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) :
    ∃ C > (0:ℝ), ∃ A₀ > (0:ℝ), ∃ C' > (0:ℝ), ∃ A' > (0:ℝ), ∀ᶠ i in l₀,
      ∃ p : Grade.Raw t.gain t.book μ C A₀ Δ, ∃ q : Grade.Raw t'.gain t'.book μ' C' A' Δ,
      p.K = V.kernel (γ (z i)) ∧ p.δ = V.exponent (γ (z i)) ∧ p.x = x (γ (z i)) ∧
      p.D = ((D₁) (z i)).toLinearMap ∧
      q.K = p.K ∧ q.δ = p.δ ∧ q.x = x' (γ (z i)) ∧ q.D = ((D₂) (z i)).toLinearMap ∧
      p.D = q.D := by
  obtain ⟨_,_,_,_,_,_,_,C,hC,A₀,hA,hs⟩ := h
  obtain ⟨_,_,_,_,_,_,_,C',hC',A',hA',hs'⟩ := h'
  refine ⟨C,hC,A₀,hA,C',hC',A',hA',?_⟩
  filter_upwards [hs I l₀ z hz he,hs' I l₀ z hz he] with i hi hj
  obtain ⟨_,p,_,hδ,hx,hD,hK,_⟩ := hi
  obtain ⟨_,q,_,hδ',hx',hD',hK',_⟩ := hj
  have hk := hK.trans hK'.symm
  have hd := hδ.trans hδ'.symm
  exact ⟨p,q,hK,hδ,hx,hD,hk.symm,hd.symm,hx',hD',p.dual_eq q hends hk hd⟩

theorem OnArc.same_inverse [l₀.NeBot]
    (h : OnArc.{uΞ} t J V g μ hμ x γ) (h' : OnArc.{uΞ} t' J' V g μ' hμ' x' γ)
    (hends : t.frame.ends = t'.frame.ends)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) :
    (D₁) =ᶠ[𝓝 0] (D₂) := by
  obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := h.together h' hends hz he
  have h₁ : AnalyticAt ℝ (D₁) 0 := h.2.2.2.2.2.2.1
  have h₂ : AnalyticAt ℝ (D₂) 0 := h'.2.2.2.2.2.2.1
  refine (h₁.frequently_eq_iff_eventually_eq h₂).mp (hz.frequently (Eventually.frequently ?_))
  filter_upwards [hs] with i hi
  obtain ⟨p,q,_,_,_,hD,_,_,_,hD',heq⟩ := hi
  exact ContinuousLinearMap.ext fun w =>
    DFunLike.congr_fun (hD.symm.trans (heq.trans hD')) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

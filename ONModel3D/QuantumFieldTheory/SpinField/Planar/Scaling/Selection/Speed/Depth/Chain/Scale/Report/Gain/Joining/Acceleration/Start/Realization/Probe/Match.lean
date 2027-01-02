module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Velocity

/-! The matched short and long tables determine one analytic field for every stationary jet of the long chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Selection.Return.Local.Response (euler_dot project_parameter)
open Letter.Period
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Joint.Arc (backward detector)
open Measured (euler)
open MvPowerSeries
open scoped Classical Matrix


open Network Network.Flow Network.Flow.Joint
open Network.Flow.Joint.Arc (Match Reads)
open Letter.Period.Magnetic.Germ (sample)
open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Separated (along speed)
variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Flow.Family → ℝ}
    {F : Flow.Frame κ} {H : Flow.Frame τ} {o : F.Tables} {p : H.Tables} {r : ℕ}
    {s : F.Solvable σ₁ N r o V} {t : H.Solvable σ₂ U r p W}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0}
    {D : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {X Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {w b : Wide} {l : ℕ}
    {C : Joint.Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (a : Match s t hz I D X Y w l C)

set_option maxHeartbeats 1600000 in
theorem matched (hb : 0 < b.val) (hu : b.val < w.val) (hw : w.val ≤ 1/10)
    {g : Table.Map F.Tone → Fin r → ℝ}
    (hg : AnalyticAt ℝ g (F.slice o w.width)) (hr : Reads Z o X w g)
    {x : (Fin r → ℝ) → Joint.Space F H}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = Joint.base F H o p b.val)
    (ht : ∀ M i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X b.val) (scaled H Y b.val) i))
    (hC : AnalyticAt ℝ C (Joint.base F H o p w.val))
    {J : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ}
    (hJ : Joint.probe H s b w g (Joint.base F H o p b.val) = J.toContinuousLinearMap)
    (L : ∀ M, Matrix (Fin r) (Fin r) (Separated.Quotient Z M))
    (hI : ∀ M n (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n),
      (Separated.along hn ψ).mapMatrix (L M) *ᵥ Separated.speed ψ =
        fun i => euler n (specialize ψ (I i))) :
    Driven Z I a.second (field (Pi.basisFun ℝ (Fin r)) J
      (Joint.probe H s b w g ∘ x) (C ∘ Joint.widen F H b.val w.val ∘ x)) := by
  have hp := (Joint.probe_analytic H p s hu hg).comp_of_eq hx h₀
  have hj : (Joint.probe H s b w g ∘ x) 0 = J.toContinuousLinearMap := by
    rw [Function.comp_apply,h₀,hJ]
  refine driven _ J _ _ hp hj (a.narrow hu.le hC 0 hx h₀ (ht 0)).1 a.first L
    (fun M => (a.narrow hu.le hC M hx h₀ (ht M)).2.1) hI ?_
  exact fun M n hn ψ => a.velocity hb hu hw hg hr hx h₀ (ht M) hn ψ (hI M n hn ψ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end

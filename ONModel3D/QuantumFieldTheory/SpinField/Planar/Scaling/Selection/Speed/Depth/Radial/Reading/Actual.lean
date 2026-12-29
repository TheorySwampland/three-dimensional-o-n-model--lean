module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Leading

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

open MeasureTheory
variable {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ℕ → V} {r : ℕ → X →L[ℝ] G}
    {e : Chart.Equation (S.Z 0) G D Y}
    {I : Insertion μ (S.Z 0) S.L e.period A C}

open IsLocalRing Residue.Restriction UniqueCFT.Rigidity.Arc

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]
    [CompleteSpace V] [CompleteSpace U] {J : G ≃L[ℝ] E}

variable {κ : Type} {g : κ → MvPowerSeries ι ℂ} {f : X → X}

/-- Every selection order is available after a single measurement of
the period, before selecting a compact chart for the analytic force. -/
theorem actual [l.NeBot]
    (v : Reading (S := S) e I b F h read channel l w z r d)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0)) {k : ℕ} (hk : 0 < k)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0)
    (hdim : finrank ℝ X = finrank ℝ G)
    (hA : AnalyticAt ℝ A (S.Z 0)) (hC : AnalyticAt ℝ C (S.Z 0))
    (hJ : S.P.comp (A (S.Z 0)) = J.toContinuousLinearMap)
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (S.Z 0), (Layer.calibrated S J A e.period).Compatible op x)
    (hf : AnalyticAt ℝ f 0) (hint : ∀ j, Dependent F (g j))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range g))
    (m : ℕ) :
    Nonempty (Residue.Actual ((Layer.calibrated S J A e.period).replace f)
      h l (Layer.point S C z r d) (Measured.cost d w k) (fun n => w n ^ k) m X Λ) := by
  have hu := Transfer.positiveScale hw ht hk v.upper
  obtain ⟨hD,⟨a⟩⟩ := (v.visit hw ht hk).layer hz hd hZ hu hdim hA hC hJ hb hcomp
  exact a.actual hz hd hZ hD (hdim.trans J.toLinearEquiv.finrank_eq) hu.zero
    (Measured.positive hw d k) (a.observed.drift.limits a.observed.finite hf hint hmod) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
end

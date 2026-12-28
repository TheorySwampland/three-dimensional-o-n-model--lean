module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Insertion

/-! Construct a selection layer on the true trajectory from a measured period and its integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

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
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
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

/-- Measurements before the table correction and the change to magnetic coordinates.
Only the actual one-period insertion is compared at the new letter base. -/
structure Visit (e : Chart.Equation (S.Z 0) G D Y)
    (I : Insertion μ (S.Z 0) S.L e.period A C)
    (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ) (h : X → H)
    (read : Λ → X) (channel : Λ → Λ) (l : Filter ℕ) (w ε : ℕ → ℝ)
    (z : ℕ → V) (r : ℕ → X →L[ℝ] G) (d : ℕ → X) where
  raw : Family ℕ X V
  u : Family ℕ X X
  R : Family ℕ X (X →L[ℝ] G)
  contact : Observations l b F w h S.Z read channel raw u ∧
    Adjacent l w d raw ∧ Adjacent l w d u
  letter : BoundedCoeff l u
  initial : ∀ n, origin (u n) = d n
  table : ∀ᶠ n in l, (origin (raw n) = z n ∧ origin (R n) = r n) ∧
    (origin (raw (n+1)) = z (n+1) ∧ origin (R (n+1)) = r (n+1))
  upper : d =O[l] w
  detected : ∃ k > (0:ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → k * w n ≤ ‖d n‖
  rank : Nondegenerate l R
  response : BoundedCoeff l R ∧ BoundedCoeff l (fun n => R (n+1)) ∧
    Translates l w d R (fun n => R (n+1))
  period : e.Sample l w raw u R
  kernel : Family ℕ X (G →L[ℝ] U)
  evaluates : Evaluates l w raw I.full kernel
  insertion : Modulo l w u (derivative (Move.read S.L raw)) (kernel ⋄ R)

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]
    [CompleteSpace V] [CompleteSpace U] [l.NeBot] {J : G ≃L[ℝ] E}

theorem Visit.layer (v : Visit (S := S) e I b F h read channel l w ε z r d)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : PositiveScale l w)
    (hdim : finrank ℝ X = finrank ℝ G)
    (hA : AnalyticAt ℝ A (S.Z 0)) (hC : AnalyticAt ℝ C (S.Z 0))
    (hJ : S.P.comp (A (S.Z 0)) = J.toContinuousLinearMap)
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (S.Z 0), (calibrated S J A e.period).Compatible op x) :
    (calibrated S J A e.period).D (S.Z 0) = 0 ∧
    Nonempty (Residue.Layer (calibrated S J A e.period) b F h l (point S C z r d) w ε X Λ) := by
  obtain ⟨_,ht⟩ := hA
  obtain ⟨_,hc⟩ := hC
  obtain ⟨_,hm⟩ := e.period_analytic
  obtain ⟨ho,hs,hu⟩ := v.contact
  obtain ⟨hR,hR',htr⟩ := v.response
  have h₀ := (ho.finite.first hz hd hZ 0).1
  have he : (fun n => origin (v.u n)) = d := funext v.initial
  have hstep : Translates l w (fun n => origin (v.u n)) v.R (fun n => v.R (n+1)) := by
    rw [he]
    exact htr
  have hspeed := v.upper
  rw [← he] at hspeed
  have hL := e.measured v.period hm ho.bounded h₀ hw hspeed v.letter hR hR' hstep
  have hM := period_zero ho hz hd hZ hw hm hdim hR v.rank hL
  have hcorr := I.raw ht hc hm hM ho.bounded h₀ hw v.letter hR hL v.evaluates v.insertion
  refine of_raw ho hz hd hZ hw v.upper v.detected v.letter hR v.rank hdim ?_ hs hu
    (Adjacent.of_translates htr) hc ht hm hJ hcorr hL hb hcomp
  filter_upwards [v.table] with n hn
  exact ⟨⟨hn.1.1,hn.1.2,v.initial n⟩,⟨hn.2.1,hn.2.2,v.initial (n+1)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end

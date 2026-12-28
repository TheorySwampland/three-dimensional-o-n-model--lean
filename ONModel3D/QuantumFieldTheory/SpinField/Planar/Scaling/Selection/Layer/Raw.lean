module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Prediction

/-! Use the raw period response and the two measured letter endpoints to construct a calibrated layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {C : V → G →L[ℝ] V}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

variable {z : ℕ → V} {r : ℕ → X →L[ℝ] G} {J : G ≃L[ℝ] E}

def calibrated (S : ReferenceData X E V U T) (J : G ≃L[ℝ] E)
    (A : V → G →L[ℝ] U) (M : V → G →L[ℝ] G) : ReferenceData X E V U T :=
  {S with W := Chart.table S.P J A, D := Chart.drift S.P J A M}

omit [FiniteDimensional ℝ X] in
theorem next {a : ℕ → ℝ} {q : ℕ → ℤ → Λ}
    (ht : a =O[l] w) (ho : ∀ n, origin (u n) = read (q n 1) - read (q n 0))
    (h : Agree l a (values u (fun _ => d))
      (fun _ n => read (q (n+1) 1) - read (q (n+1) 0))) :
    Adjacent l w d u :=
  (Adjacent.of_reading read q ho h).of_scale ht

variable [FiniteDimensional ℝ G] [CompleteSpace V] [CompleteSpace U] [l.NeBot]

theorem of_raw (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : PositiveScale l w)
    (h₀ : d =O[l] w)
    (hl : ∃ k > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → k * w n ≤ ‖d n‖)
    (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hi : Nondegenerate l R) (hdim : finrank ℝ X = finrank ℝ G)
    (he : ∀ᶠ n in l, Match raw R u z r d n ∧ Match raw R u z r d (n+1))
    (hs : Adjacent l w d raw) (hs' : Adjacent l w d u) (hsR : Adjacent l w d R)
    (hc : HasFPowerSeriesAt C c (S.Z 0))
    (ht : HasFPowerSeriesAt A t (S.Z 0)) (hm : HasFPowerSeriesAt M m (S.Z 0))
    (hJ : S.P.comp (A (S.Z 0)) = J.toContinuousLinearMap)
    (hr : Modulo l w u (derivative (Move.read S.L raw) +
        (fixed X S.L ⋄ multiplier (S.Z 0) c raw R) ⋄ derivative u)
      (atTable t (S.Z 0) raw ⋄ R))
    (hL : Modulo l w u (R ⋄ (identity ℕ X X + derivative u))
      ((identity ℕ X G + atTable m (S.Z 0) raw) ⋄ R))
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ v in 𝓝 (S.Z 0), (calibrated S J A M).Compatible op v) :
    (calibrated S J A M).D (S.Z 0) = 0 ∧
    Nonempty (Residue.Layer (calibrated S J A M) b F h l (point S C z r d) w ε X Λ) := by
  have hM := period_zero ho hz hd hZ hw hm hdim hR hi hL
  refine ⟨Chart.drift_zero S.P J A hM,?_⟩
  have ht₀ := (ho.finite.first hz hd hZ 0).1
  have hB := (multiplier_adjacent hc ho.bounded ht₀ hR hw.zero h₀ hs hsR).1
  have hinj : Function.Injective (S.P.comp (A (S.Z 0))) := by
    rw [hJ]
    exact J.injective
  have hj := jacobian ho hz hd hZ hw ht hinj hu hi hB hr
  obtain ⟨hW,hD,hc'⟩ := Chart.normalize ht.analyticAt hm.analyticAt hJ
  have hd' := he.mono fun _ hi => hi.1.2.2
  have hv := step (S := calibrated S J A M) ho hz hd hZ hj hw hd' h₀ hl hu hR hs hs'
    hsR hc ht hm hW hD hc' hr hL hb hcomp
  exact at_point (S := calibrated S J A M) hc ht₀ ho.bounded hs hw.zero h₀ he hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end

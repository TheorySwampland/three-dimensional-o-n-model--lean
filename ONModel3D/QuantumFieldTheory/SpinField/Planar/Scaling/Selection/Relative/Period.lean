module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Origin

/-! A selection chart at a physical cluster point. Use the discrete
period of the same implicit response system as the visit equations.
The marker tests determine the ordinary metric, the vanishing
increment at the reference point and the analytic generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.HasChart

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue
open Thermal
open Thermal.Crossing (Spectrum)
open UniqueCFT.Rigidity.Arc (Dependent scalar)
open scoped Topology

variable {A ι X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {P : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {E : Type} {U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {spec : ↥(clusterLaws ν S p) → Spectrum} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {R : ReferenceData X E V U T}

variable {B : Type} {Y F Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω] {μ : Measure Ω}
    [CompleteSpace V] [∀ s, CompleteSpace (T s)]
    {J : B ≃L[ℝ] E} {A₀ : V → B →L[ℝ] U} {C₀ : V → B →L[ℝ] V}
    {Y₀ : ∀ r s, T s → B →L[ℝ] T r}
    {P₀ : ∀ s, T s → B →L[ℝ] E} {N : T 1 → B →L[ℝ] B}
    {ρ k : ℝ} {z : ℕ → V} {r : ℕ → X →L[ℝ] B} {d : ℕ → X}

open Set Chart

theorem of_lattice_period
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (rad : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (spec x))
    (hb : Bond.Recovers ν hS p) (x : ↥(clusterLaws ν S p))
    (v : Basis ι ℝ (Letter.Radial.Cubic hν hS hp rad x))
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0)
    (a : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (e : Chart.Equation (R.Z 0) B Y F)
    (I : Path.Move.Insertion μ (R.Z 0) R.L e.period A₀ C₀)
    (hA : AnalyticAt ℝ A₀ (R.Z 0)) (hC : AnalyticAt ℝ C₀ (R.Z 0))
    (hJ : R.P.comp (A₀ (R.Z 0)) = J.toContinuousLinearMap)
    (hρ : 0 < ρ) (hk : ‖J.toContinuousLinearMap‖ ≤ k)
    (hY : ∀ i ∈ Ioc (0:ℝ) 1, ∀ j ∈ Ioo 0 i,
      Majorant (Y₀ i j) (Chart.center R j) ρ (k / (i-j)) ∧
      ‖Y₀ i j (Chart.center R j)‖ ≤ k / (i-j))
    (hP : ∀ i ∈ Ioc (0:ℝ) 1,
      Majorant (P₀ i) (Chart.center R i) ρ k ∧ P₀ i (Chart.center R i) = J.toContinuousLinearMap)
    (hN : Majorant N (Chart.center R 1) ρ k)
    {L : ∀ i j, T i →L[ℝ] T j} (hL : Strip.Restricts (Chart.center R) L P₀ Y₀)
    (b₀ : Basis ι ℝ E)
    (ht : Period.Lattice hν hS hp rad x v a
      (Canonical.observation (Chart.center R) J P₀ Y₀ N b₀))
    (he : ∀ᶠ v in 𝓝 (R.Z 0),
      (∀ i ∈ Ioc (0:ℝ) 1, ∀ j ∈ Ioo 0 i, (R.R i).comp (A₀ v) = Y₀ i j (R.R j (R.L v))) ∧
      (∀ i ∈ Ioc (0:ℝ) 1, R.P.comp (A₀ v) = P₀ i (R.R i (R.L v))) ∧
      e.period v = N (R.R 1 (R.L v)))
    (hvis : ∀ n (g : Fin n → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ u, u ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) u) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) x.val →
      Nonempty (Selection.Layer.Visit (S := R) e I b (Experiment.drift K b D P)
        (fun x i => g i (b.equivFunL x)) D.read K.push (map σ atTop)
        (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) z r d)) :
    HasChart ν S p x.val := by
  have hdim : finrank ℝ X = finrank ℝ B := by
    rw [J.toLinearEquiv.finrank_eq,finrank_eq_card_basis b,finrank_eq_card_basis b₀]
  have ho := Canonical.bound (Chart.center R) J P₀ Y₀ N b₀ hρ hP hY hN hL
  obtain ⟨G,hG,_,hu⟩ := Period.lattice hν hS hp rad x hb v a (a.normalized_of_column t hx) ht
  obtain ⟨u⟩ := hu 0
  have hn : ‖N (Chart.center R 1)‖ ≤ k := by
    rw [u.origin a.flat (hP 1 ⟨one_pos,le_rfl⟩).2,norm_zero]
    exact (norm_nonneg _).trans hk
  obtain ⟨op,hb',hc⟩ := Chart.controlled hρ hk hY hP hN hn he
  refine HasChart.of_period (R := Selection.Layer.calibrated R J A₀ e.period)
    (x := Selection.Layer.point R C₀ z r d)
    hν hS hp hs hℓ hβ hH hv hZ (hdim.trans J.toLinearEquiv.finrank_eq) a t hx ho hu hG ?_
  intro n g hg hgen σ hσ hq
  obtain ⟨v⟩ := hvis n g hg hgen σ hσ hq
  have hw : Meet.PositiveScale (map σ atTop) (Speed.cost H β s₀ ℓ) :=
    ⟨Eventually.of_forall fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _),
      (hH.tendsto_cost s₀ hℓ hβ).mono_left hσ⟩
  exact v.layer a.drift_zero a.drift_flat hZ hw hdim hA hC hJ hb' hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.HasChart
end

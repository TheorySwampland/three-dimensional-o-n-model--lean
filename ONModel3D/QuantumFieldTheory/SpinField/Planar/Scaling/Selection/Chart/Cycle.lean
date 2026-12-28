module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative

/-! Build a selection chart from the measured period system and a single real letter experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.HasChart

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue
open UniqueCFT.Rigidity.Arc (Dependent scalar)
open scoped Topology

variable {A ι X α : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {P : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {O : Terminal.Observation ι α} {G : X →L[ℝ] X →L[ℝ] ℝ}
    {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {R : ReferenceData X E V U T}

variable {B Y F Ω : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω] {μ : Measure Ω}
    [CompleteSpace V] [∀ s, CompleteSpace (T s)]
    {J : B ≃L[ℝ] E} {A₀ : V → B →L[ℝ] U} {C₀ : V → B →L[ℝ] V}
    {Y₀ : ∀ r s, T s → B →L[ℝ] T r}
    {P₀ : ∀ s, T s → B →L[ℝ] E} {N : T 1 → B →L[ℝ] B}
    {ρ k : ℝ} {z : ℕ → V} {r : ℕ → X →L[ℝ] B} {d : ℕ → X}

open Set Chart

theorem of_cycle
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : finrank ℝ X = finrank ℝ B)
    (a : Experiment K b D P q)
    (hr : Responds K P (force K b D P) O) (ho : Scale.OneLoss O)
    (ht : Balanced K q P (force K b D P) a.zero (fun i j => G (b j) (b i)))
    (hG : ∀ u : X, u ≠ 0 → 0 < G u u)
    (hres : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ¬(∀ᶠ z in 𝓝 (0:X), (fun i => g i (b.equivFunL z)) = 0) →
      ∃ J : Type, Finite J ∧ ∃ C : Cover J ι (fun z : X => fun i => g i (b.equivFunL z)),
        Nonempty (Resolution C))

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
    (hN : Majorant N (Chart.center R 1) ρ k) (hn : ‖N (Chart.center R 1)‖ ≤ k)
    (he : ∀ᶠ v in 𝓝 (R.Z 0),
      (∀ i ∈ Ioc (0:ℝ) 1, ∀ j ∈ Ioo 0 i, (R.R i).comp (A₀ v) = Y₀ i j (R.R j (R.L v))) ∧
      (∀ i ∈ Ioc (0:ℝ) 1, R.P.comp (A₀ v) = P₀ i (R.R i (R.L v))) ∧
      e.period v = N (R.R 1 (R.L v)))
    (hvis : ∀ n (g : Fin n → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ u, u ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) u) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Nonempty (Selection.Layer.Visit (S := R) e I b (Experiment.drift K b D P)
        (fun x i => g i (b.equivFunL x)) D.read K.push (map σ atTop)
        (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) z r d)) :
    HasChart ν S p Q := by
  obtain ⟨op,hb,hc⟩ := Chart.controlled hρ hk hY hP hN hn he
  refine HasChart.of_experiment (R := Selection.Layer.calibrated R J A₀ e.period)
    (x := Selection.Layer.point R C₀ z r d)
    hν hS hp hs hℓ hβ hH hv hZ (hdim.trans J.toLinearEquiv.finrank_eq) a hr ho ht hG hres ?_
  intro n g hg hgen σ hσ hq
  obtain ⟨v⟩ := hvis n g hg hgen σ hσ hq
  have hw : Meet.PositiveScale (map σ atTop) (Speed.cost H β s₀ ℓ) :=
    ⟨Eventually.of_forall fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _),
      (hH.tendsto_cost s₀ hℓ hβ).mono_left hσ⟩
  exact v.layer a.drift_zero a.drift_flat hZ hw hdim hA hC hJ hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.HasChart
end

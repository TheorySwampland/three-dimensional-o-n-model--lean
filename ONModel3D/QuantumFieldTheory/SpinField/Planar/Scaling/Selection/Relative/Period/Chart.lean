module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Chart

/-! Selection using the discrete measured return. An ordinary
metric and one family of tests at each finite cutoff supply both
the response and the relative pairing on the detector chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue MvPowerSeries
open UniqueCFT.Rigidity.Arc (Dependent scalar)
open scoped Topology

variable {A ι X α : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {P : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {O : Terminal.Observation ι α} {G : X →L[ℝ] X →L[ℝ] ℝ}
    {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {x : ℕ → E}
    {R : ReferenceData X E V U T}

theorem HasChart.of_period
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (a : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = C (t i) + MvPowerSeries.X i)
    (ho : Scale.OneLoss O)
    (ht : ∀ M, Nonempty (Period.Test (force K b D P) O a.zero (fun i j => G (b j) (b i)) M))
    (hG : ∀ u : X, u ≠ 0 → 0 < G u u)
    (hvis : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      R.D (R.Z 0) = 0 ∧ Nonempty (Layer R b (Experiment.drift K b D P)
        (fun z i => g i (b.equivFunL z)) (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) X (Letters A))) :
    HasChart ν S p Q := by
  obtain ⟨r,g,hg,hi⟩ := (Period.discrete ht).generators a.zero a.flat ho.growth
  have hint (i : Fin r) := (hi _).mp (Ideal.subset_span (Set.mem_range_self i))
  have he (i : ι) (d : ι →₀ ℕ) : (coeff d (Experiment.drift K b D P i)).im = 0 := by
    change (coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (force K b D P i))).im = 0
    rw [coeff_map]
    exact Complex.ofReal_im _
  obtain ⟨f,hf,hrel,hm,_,L,hL,hb⟩ :=
    (a.pairing (Period.balanced a t hx ht)).exists_replacement b hG he
      a.drift_zero a.drift_flat hg hint (fun z => (hi z).mpr)
  let h := fun z : X => fun i => g i (b.equivFunL z)
  have ha (i : Fin r) : AnalyticAt ℝ (fun z => h z i) 0 :=
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  refine HasChart.of_analytic_visits (F := R.replace f) (x := x) (h := h) X (Letters A) ha
    hν hS hp hs hℓ hβ hH hv hZ hrel hf hdim hL hb ?_
  intro σ hσ hq k
  obtain ⟨hd,⟨u⟩⟩ := hvis r g hg hi σ hσ hq
  exact u.actual a.drift_zero a.drift_flat hZ hd hdim
    ((hH.tendsto_cost s₀ hℓ hβ).mono_left hσ)
    (fun n => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _))
    (u.observed.drift.limits u.observed.finite hf hint hm) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

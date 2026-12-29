module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment

/-! Simultaneously select real stationary references from the
original word expansion, finite positive trials and the scalar
comparison of finite reports. All experiments in a test precede
the construction of the limiting magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module Reference Residue
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A}

def FiniteAt (K : Channel m A) (U : Reader A) (M : SpinTest 2 → ℝ) (p : Table A) : Prop :=
  ∃ (Ω : ℕ → Type) (_ : ∀ n, TopologicalSpace (Ω n)) (_ : ∀ n, MeasurableSpace (Ω n))
    (_ : ∀ n, CompactSpace (Ω n)) (_ : ∀ n, OpensMeasurableSpace (Ω n))
    (T : ∀ n, Tilt (Ω n)) (r : Seminorm ℝ (SpinTest 2)),
    Nonempty (Tilt.Calibration T r M) ∧ Symmetric T ∧ Meet.Restart.Regular U ∧
    ∀ s a, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      dist (K.advance^[k] (U.initial (T n).law) s a) (K.advance^[k] p s a) ≤ ε

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

omit [MeasurableSingletonClass A] in
theorem FiniteAt.realize {U : Reader A} {M : SpinTest 2 → ℝ} {p : Table A}
    (h : FiniteAt K U M p) (hp : K.advance p = p) : Admits K U (line M) p := by
  obtain ⟨_,_,_,_,_,_,_,⟨l⟩,hs,hr,hc⟩ := h
  exact ⟨l.trials,translation l hs,recover_of_close l hr hp hc⟩

variable {ι X κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Detector A X} {b : Basis ι ℝ X} {q : Letters A}
    {p : X → Table A} {P : Pattern A → MvPowerSeries ι ℝ}
    {U : X → Reader A} {M : X → SpinTest 2 → ℝ} {g : κ → (ι → ℝ) → ℝ}

theorem family (h : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hi : Generates (Experiment.drift K b D P) g) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hR : Recognizes b (force K b D P) P p)
    (ha : ∀ᶠ z in 𝓝 0, ∀ x : Pattern A, AnalyticAt ℝ (fun y => p y x.1 x.2) z)
    (hp : Prepare.Tests (fun z : X => fun i => g i (b.equivFunL z))
      (fun z => FiniteAt K (U z) (M z) (p z))) :
    Nonempty (Family K D (fun z : X => fun i => g i (b.equivFunL z)) U (line ∘ M) p) := by
  let f := fun z : X => fun i => g i (b.equivFunL z)
  have he (i : κ) : AnalyticAt ℝ (fun z => f z i) 0 :=
    (hg i).comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)
  have hz : f 0 = 0 := by
    funext i
    change g i (b.equivFunL 0) = 0
    rw [map_zero]
    exact hi.zero h.drift_zero i
  refine simultaneous hz ?_ ?_
  · have ht := hR.fixed h.carries h.zero hi hg ha
    filter_upwards [ht,Prepare.near_zero he hz hp] with z hu hv hs
    exact (hv hs).realize (hu hs)
  have hd := D.analytic_defect p fun y => ha.self_of_nhds ⟨D.sites,y⟩
  have hv := (hR.traces D).defect t hx hi hg
  exact (Prepare.identity he hz hv (hd.eventually_analyticAt.mono fun _ h _ => h)).mono
    fun _ h he => h he ()

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end

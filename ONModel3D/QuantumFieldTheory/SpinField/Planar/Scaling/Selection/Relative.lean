module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Slow

/-! Selection from a single letter experiment and its actual layers.
Both the real generators and the relative analytic drift are reconstructed
before choosing visits. A resolution is needed only when the generated
ideal is nonzero as a real analytic germ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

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
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {x : ℕ → E}
    {R : ReferenceData X E V U T}

theorem HasChart.of_experiment
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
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
    (hvis : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      R.D (R.Z 0) = 0 ∧ Nonempty (Layer R b (Experiment.drift K b D P)
        (fun z i => g i (b.equivFunL z)) (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) X (Letters A))) :
    HasChart ν S p Q := by
  obtain ⟨r,g,hg,hi,f,hf,hrel,hm,_,⟨L,hL,hb⟩,_⟩ := a.potential hr ho ht hG
  have hint (i : Fin r) := (hi _).mp (Ideal.subset_span (Set.mem_range_self i))
  let h := fun z : X => fun i => g i (b.equivFunL z)
  have hn (n) : 0 < Speed.cost H β s₀ ℓ n :=
    add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _)
  have hact (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
      (hq : HasFieldLimit atTop
        (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q) (k : ℕ) :
      Nonempty (Actual (R.replace f) h (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) k X (Letters A)) := by
    obtain ⟨hd,⟨u⟩⟩ := hvis r g hg hi σ hσ hq
    exact u.actual a.drift_zero a.drift_flat hZ hd hdim
      ((hH.tendsto_cost s₀ hℓ hβ).mono_left hσ) hn
      (u.observed.drift.limits u.observed.finite hf hint hm) k
  by_cases hz : ∀ᶠ z in 𝓝 0, h z = 0
  · refine ⟨s₀,ℓ,β,H,hs,hℓ,hβ,hH,hv,X,inferInstance,inferInstance,inferInstance,
      fun _ => G,f,fun _ => 0,hrel,hf,?_⟩
    intro σ hσ hq
    obtain ⟨u⟩ := hact σ hσ hq 0
    have hw := (hH.tendsto_cost s₀ hℓ hβ).mono_left hσ
    have he := u.slow hZ hdim hz hw hn ((hH.next_cost s₀ hℓ hβ).mono hσ)
    refine ⟨1,zero_lt_one,0,tendsto_const_nhds,hw,Eventually.of_forall fun i => (hn i).le,
      Eventually.of_forall fun _ => by simp,he.mono fun _ h₁ h₂ => (h₁.not_ge h₂).elim,?_⟩
    intro η _
    exact ⟨0,Eventually.of_forall fun _ => by simp [hrel.vanishes]⟩
  obtain ⟨J,hJ,C,⟨d⟩⟩ := hres r g hg hi hz
  let := Fintype.ofFinite J
  exact HasChart.of_resolution (F := R.replace f) (x := x) X (Letters A) d
    hν hS hp hs hℓ hβ hH hv hZ hrel hf hdim hL hb fun σ hσ hq => hact σ hσ hq d.degree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

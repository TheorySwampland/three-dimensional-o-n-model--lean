module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Chart

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Radial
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
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {R : ReferenceData X E V U T}

open Selection.Path

variable {W Ω Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : V → W →L[ℝ] U} {N : V → W →L[ℝ] V}
    {e : Chart.Equation (R.Z 0) W Y Z}
    {I : Move.Insertion μ (R.Z 0) R.L e.period M N}
    {J : W ≃L[ℝ] E} {z : ℕ → V} {ρ : ℕ → X →L[ℝ] W} {d : ℕ → X}

/-- A discrete measured return yields selection when the table
identifies the law locally. The detector enters the precision
itself, and only its local coincidence with a null sequence is used. -/
theorem select_of_period
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ W)
    (hM : AnalyticAt ℝ M (R.Z 0)) (hN : AnalyticAt ℝ N (R.Z 0))
    (hJ : R.P.comp (M (R.Z 0)) = J.toContinuousLinearMap)
    {op : Operator E T} (hop : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (R.Z 0), (Layer.calibrated R J M e.period).Compatible op x)
    (hident : Identifies ν S p Q s₀ ℓ z (R.Z 0))
    (hlocal : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (a : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = C (t i) + MvPowerSeries.X i)
    (ho : Selection.Scale.OneLoss O)
    (ht : ∀ M, Nonempty (Period.Test (force K b D P) O a.zero (fun i j => G (b j) (b i)) M))
    (hG : ∀ u : X, u ≠ 0 → 0 < G u u)
    (hvis : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Nonempty (Reading (S := R) e I b (Experiment.drift K b D P)
        (fun x i => g i (b.equivFunL x)) D.read K.push (map σ atTop)
          (Radial.Measured.cost d (cost H β s₀ ℓ) 1) z ρ d)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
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
  exact Cap.select hν hS hp hQ hℓ hβ hH hv a.drift_zero a.drift_flat
    hZ hdim hM hN hJ hop hcomp hf hint hm hrel ha hL hb hident hlocal (hvis r g hg hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
end

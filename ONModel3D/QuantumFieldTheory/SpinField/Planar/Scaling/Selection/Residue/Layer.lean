module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution

/-! Assemble a single selection chart from actual letter layers.
The formal drift is fixed at the cluster law. Its reality is read from
one visit. A real analytic replacement is then chosen simultaneously
for every visiting sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc
open Selection.Residue
open scoped Topology

variable {X ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {J E U V : Type*} [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {x : ℕ → E}
  {R : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {G : X →L[ℝ] X →L[ℝ] ℝ} {g : κ → (ι → ℝ) → ℝ}
  {C : Reference.Cover J ι (fun z : X => fun i => g i (b.equivFunL z))}

theorem HasChart.of_layer (B Λ : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (D : Resolution C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hD : R.D (R.Z 0) = 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (ht : FormalPairingTest F (fun i j => (G (b j) (b i) : ℂ)))
    (hG : ∀ u : X, u ≠ 0 → 0 < G u u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hint : ∀ i, Dependent F (scalar (g i)))
    (hgen : ∀ z, Dependent F z → z ∈ Ideal.span (Set.range fun i => scalar (g i)))
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Nonempty (Layer R b F (fun z i => g i (b.equivFunL z)) (map σ atTop) x
        (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) B Λ)) :
    HasChart ν S p Q := by
  obtain ⟨σ, ht₀, hq⟩ := exists_probe_visit hν hS hp hQ hs hℓ hβ hH hv
  obtain ⟨a⟩ := hvis σ ht₀ hq
  obtain ⟨f, hf, hrel, hm, _, L, hL, he⟩ :=
    ht.exists_replacement b hG a.observed.drift.real hz hd hg hint hgen
  refine HasChart.of_resolution (F := R.replace f) (x := x) B Λ D
    hν hS hp hs hℓ hβ hH hv hZ hrel hf hdim hL he ?_
  intro τ hτ hu
  obtain ⟨r⟩ := hvis τ hτ hu
  exact r.actual hz hd hZ hD hdim ((hH.tendsto_cost s₀ hℓ hβ).mono_left hτ)
    (fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _))
    (r.observed.drift.limits r.observed.finite hf hint hm) D.degree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

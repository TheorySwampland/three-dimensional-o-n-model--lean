module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Power

/-! Selection from a local gain estimate along visits to one cluster law.
All observations are separated component words in the original probe
unit. Neither the mesh nor its phase is used to restrict the conclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory
open scoped Topology

/-- One fixed word, measured in the same unit at every spacing. -/
def measurement (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (i : Separate.Test) (a : Spacing) : ℝ :=
  Separate.read i (law ν S (probeUnit ν S p) a)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {β s₀ ℓ : ℝ}

/-- Cost control is required only at the initial endpoint of each step.
In particular there is no hypothesis at the first exit. -/
theorem select_of_gain
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    {U : ℕ → ℝ} {a A δ : ℝ} (ha : 0 < a) (hA : 0 < A) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : ∀ᶠ i in (atTop ⊓ comap (fun i =>
        law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ i)) (𝓝 Q)),
      Gain (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) U a A δ i) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} ∧
      ∃ t₁, IntegrableOn H (Set.Ioi t₁) := by
  let ε := Speed.error β ∘ Speed.time s₀ ℓ
  have hε : ∀ i, 0 ≤ ε i := fun i => (Speed.error_pos _ _).le
  have hε' : ∀ i, ε i ≤ 1 := fun i =>
    Speed.error_le_one (add_nonneg hs (mul_nonneg hℓ.le (Nat.cast_nonneg i))) β
  have hw := hH.cost_nonneg β s₀
  obtain ⟨G, c, C, hc, hC, hstep⟩ := exists_control (U := U) ha hA hδ hδ' hw hε hε'
  obtain ⟨s, hs', t, ht, hst⟩ := eventually_inf.mp hg
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp ht
  have hshort : Short (Speed.cost H β s₀ ℓ)
      (fun i => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ i) ∈ V) := by
    refine short_of_control (H := G) hw hε (hH.tendsto_cost s₀ hℓ hβ)
      hc hC hδ (Speed.summable_error s₀ hℓ hβ hδ) ?_
    filter_upwards [hs'] with i hi hi'
    exact hstep i (hst i ⟨hi, hsub hi'⟩)
  have hmesh := Speed.vanishing_mesh s₀ hℓ
  obtain ⟨hl, hsingle⟩ := hshort.probeLimit hν hS hp hmesh hQ hV (measurement ν S p)
    Separate.read (fun _ _ _ h => Separate.sync h) (fun _ h => Separate.eq hν hS hp h hQ)
    (Speed.speed s₀ hℓ hβ hH hv) (Speed.shift s₀ hℓ hβ hH hv)
  refine ⟨hl, hsingle, hH.integrable_of_summable hℓ (hshort.summable hw ?_)⟩
  exact (hl.1.comp (Ratio.tendsto_atBot_of_vanishing hmesh)).eventually hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

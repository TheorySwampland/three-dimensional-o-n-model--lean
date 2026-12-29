module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Outer

/-! A single vanishing reading controls the whole fixed window.
For earlier times we pass out to the original mirror and then
interpolate back to the earlier physical plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal)
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (error)
open MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)} {t : ℕ → ℝ}

open Critical.Interaction
open Discrete.Change.Coarse (trajectory)
open Discrete (vector)
open Speed (spacing)
open Mesh

theorem shifts (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
    (ht : Tendsto t atTop atTop) (hz : Tendsto (fun i => signal V (t i)) atTop (𝓝 0)) :
    ∀ u : ℝ, Tendsto (fun i => signal V (t i+u)) atTop (𝓝 0) := by
  intro u
  rcases le_total 0 u with hu|hu
  · exact forward h ht hz hu
  exact terminal_zero hν h (later ht u) (inner_zero hν h ht hu (outer_zero hν h ht hz hu))

theorem observation (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ → ∀ j : Fin 3,
          let V := trajectory ν k hk D α κ A
          ∃ (T : Template (signal V)) (K t₀ : ℝ),
            (∀ s, T.X s = vector (spacing s) (V s) j) ∧ Table V T α κ ξ t₀ K ∧
            ∀ {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}, IsRawField S → p ≠ 0 →
            ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
              Tendsto (fun i => signal V (t i)) atTop (𝓝 0) →
              Scales μ (-Observation.rate μ p) ∧
                Conformal (Magnetic.kernel μ) (-Observation.rate μ p) := by
  obtain ⟨α,γ,D,hα,hα',hγ,hγ',hD,h⟩ := tables hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [h] with k hf
  intro hk A κ ξ hA hγA ha hs hξ hδ j V
  obtain ⟨T,K,hj,_,hT,hp⟩ := hf hk A κ ξ hA hγA ha hs hξ hδ j
  obtain ⟨t₀,hw⟩ := hT.exists
  refine ⟨T,K,t₀,hj,hw,?_⟩
  intro S p μ hS hp' t ht hl hz
  exact hp hS hp' ht hl (shifts hν hw ht hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

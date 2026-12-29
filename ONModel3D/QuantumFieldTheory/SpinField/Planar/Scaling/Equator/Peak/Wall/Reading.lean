module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point

/-! # A common physical table

The direction of the readout is chosen in advance. The tensor
estimate, the speed estimate, and the cost of changing the wall
all hold on the very same trajectory. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Mesh (Parameters)
open Observation.Estimate.Discrete (vector)
open Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Equator.Trace.Source.Local.Report.External.Shell (speed)
open scoped Topology

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

/-- Select a table as late as needed for the physical transfers.
The rates of the exponential majorant are chosen after the table. -/
theorem readings (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    ∃ (α γ D : ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ →
          let V := trajectory ν k hk D α κ A
          Discrete.Common.TensorWindow V ξ ∧
          ∃ (T : Template (Discrete.signal V)) (K : ℝ),
            (∀ t, T.X t = vector (Speed.spacing t) (V t) j) ∧
            (∀ᶠ t in atTop, Discrete.signal V t = 3 * prediction (T.X t) (terminal t)) ∧
            (∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K) ∧
            ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
              ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K ∧
                ∀ ρ : ℝ, 0 ≤ ρ → ρ < η → ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
                  Speed.Bound (Speed.exponential (Discrete.signal V) t₀ ρ) β
                    (measurement ν S p i ∘ Speed.spacing) := by
  obtain ⟨α,γ,D,_,_,hα,hα',hγ,hγ',hD,_,_,_,_,hk⟩ := speed hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [hk] with k hk'
  intro hk A κ ξ hA hγA hp hs hξ hδ V
  obtain ⟨ht,_,K,hK,hv⟩ := (hk' hk).2 A κ ξ hA hγA hp hs hξ hδ
  have hv' := fun ρ hρ => trajectory_local_ratio hν hk D hp hA.le (ρ := ρ) hρ
  let T := Rigid.Quiet.forceTemplate hν hv' j
  have hξ₁ : ξ < 1 := hδ.trans (by
    linarith only [hp.alpha_le,mul_le_mul_of_nonneg_left hp.kappa_lt.le hp.alpha.le])
  have htable : ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K := by
    filter_upwards [hK] with t₀ hu
    exact ⟨hα,hp.kappa,hξ,hξ₁,hδ,hu.2.2,hu.2.1,hu.1,rfl,fun _ => ⟨j,rfl⟩⟩
  refine ⟨ht,T,K,fun _ => rfl,?_,htable,?_⟩
  · filter_upwards [hv' 1 one_pos] with t hu
    obtain ⟨_,_,hl,_⟩ := hu
    exact Rigid.Quiet.total t hl.cubic j
  · intro S p hS hp'
    obtain ⟨η,hη,hspeed⟩ := hv hS hp'
    exact ⟨η,hη,htable.and hspeed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

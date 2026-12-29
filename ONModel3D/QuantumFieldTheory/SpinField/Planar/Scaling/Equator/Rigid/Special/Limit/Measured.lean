module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Uniform

/-! Integer logarithmic times suffice to detect the physical obstruction.
No summability, prior choice of a primary law or trace experiment is
needed for this measurement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (Raw signal vector)
open Peak.Wall (Table Template terminal)
open Speed (spacing)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {V : ℝ → Raw} {j : Fin 3}

theorem measured_on_grid (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    ∃ α κ A D : ℝ, Parameters α κ ∧ 1 < A ∧ κ*A*3 < 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        let V := trajectory ν k hk D α κ A
        (Tendsto (fun n : ℕ => raw ν V j n) atTop (𝓝 0) ↔
          Tendsto (signal V) atTop (𝓝 0)) ∧
        (Tendsto (fun n : ℕ => raw ν V j n) atTop (𝓝 0) →
          ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 → Measured ν S p) := by
  obtain ⟨α,κ,A,_,D,hκ,hA,hsize,_,_,hD,h⟩ := walls hν
  refine ⟨α,κ,A,D,hκ,hA,hsize,hD,?_⟩
  filter_upwards [h] with k hh
  intro hk V
  obtain ⟨T,K,t₀,hj,hw,hc⟩ := hh hk j
  have h₁ (hz : Tendsto (fun n : ℕ => raw ν V j n) atTop (𝓝 0)) :
      Tendsto (signal V) atTop (𝓝 0) :=
    grid_zero hw (raw_zero hν hw j hj tendsto_natCast_atTop_atTop hz)
  refine ⟨⟨h₁,fun hz => signal_raw hν hw j hj tendsto_natCast_atTop_atTop
    (hz.comp tendsto_natCast_atTop_atTop)⟩,?_⟩
  intro hz S p hS hp
  refine (measured_iff hν hS hp).mpr fun μ hμ => ?_
  obtain ⟨t,ht,hl⟩ := Observation.realization hμ
  exact ⟨_,hc hS hp ht hl ((h₁ hz).comp ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Result
import Mathlib.Tactic.Linarith

/-! Choose the exponent before preparing the scalar insertion.
This keeps the signal, the chart and the scalar correction on
the same interior time intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Selection.Observation.Estimate.Discrete (signal vector)
open Selection.Speed (spacing)
open Peak.Curvature (Chart)
open Equator.Quiet.Profile (visitProfile magnetic_chart)
open Equator.Quiet.Profile.Primitive (Control Family Aligned)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

set_option maxHeartbeats 900000 in
structure Start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (R : Run ν S p) (F : Set (FieldLaw 2)) where
  O : Set (FieldLaw 2)
  open_set : IsOpen O
  contains : F ⊆ O
  A : Peak.Curvature.Chart (series ν S p) F O (fun P => -Equator.Quiet.Level.part hν hS hp P)
  space : A.β + A.β < R.ξ
  rate : A.γ = 1/2
  magnetic : A.profile = visitProfile hν S A.β (1/2)
  g : Control
  U : Set (FieldLaw 2)
  covers : ∀ P ∈ F, U ∈ 𝓝 P
  τ : ℝ
  J : ℝ
  X : ℝ → ℝ → ℝ → Observable
  family : Family g ν (series ν S p) U (fun t => vector (spacing t) (R.V t))
    (signal R.V) R.t₀ A.β τ X
  aligned : Aligned g ν (series ν S p) U A.β τ J X

theorem start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (R : Run ν S p) {F : Set (FieldLaw 2)} (hc : IsCompact F)
    (hF : F ⊆ primaryLaws ν S p) : Nonempty (Start hν hS hp R F) := by
  obtain ⟨O,ho,h₁,A,hβ,hγ,hm⟩ := magnetic_chart hν hS hp hF hc
    (show 0 < R.ξ/4 by linarith only [R.reading.table.power])
  have hξ : A.β + A.β < R.ξ := by linarith only [hβ,R.reading.table.power]
  have hfilter := WallFilter.filters hν hS hp hc hF
  obtain ⟨g,U,hU,τ,J,X,hx,ha⟩ := Equator.Quiet.Profile.Primitive.physical hν R.hk
    R.params R.fast R.small R.uniform R.root R.rotation R.planes R.gain
    (zero_lt_one.trans_le (R.cost 0)) (R.all 0) R.cpos R.Cpos R.reverse R.moment
    R.reading.table A.power hξ hfilter
  exact ⟨⟨O,ho,h₁,A,hξ,hγ,by rw [hβ]; exact hm,g,U,hU,τ,J,X,hx,ha⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

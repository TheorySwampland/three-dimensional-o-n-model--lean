module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Width
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis

/-! Use the measured curvature increments on the same quiet
set as the angular estimates. One common speed envelope then
works for all separating probes and every positive step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Selection
open Peak Peak.Curvature Peak.Wall
open Equator.Quiet.Level (Sourced)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Outcome (ν : Construction.Mesh.Grid.Law) (S : LatticeFamily) (p : RealTest) : Prop :=
  Rigid.Measured ν S p ∧ ∃ H : ℝ → ℝ, ∃ β : ℝ,
    (∀ ℓ > (0:ℝ), Speed.Envelope H ℓ) ∧ 0 < β ∧ β < 1 ∧
    ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing)

def Prices (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :=
  ∃ f : ℝ × ℝ → ℝ, Loop.Weight f ∧ 0 ≤ f ∧ tsupport f ⊆ Loop.patch ∧
    ∀ P ∈ primaryLaws ν S p, Sourced hν hS hp P f

namespace Scene

variable (s : Scene hν hS hp)

theorem models (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (P : FieldLaw 2)
    (hP : P ∈ s.F) (hl : Tendsto (series ν S p ∘ t) atTop (𝓝 P)) :
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ Nonempty (Width.Model u (terminal ∘ t)) := by
  obtain ⟨u,_,hu,_⟩ := Selection.Network.Height.Transport.grids
  exact ⟨u,hu,width hν hS hp ht (s.primary hP) hl hu⟩

set_option maxHeartbeats 900000 in
theorem outcome (hl : Prices hν hS hp)
    (A : s.Chart) (hβ : A.β = s.initial.A.β)
    (w : Cutoff) {ε : ℝ} (he : 0 < ε)
    (M : Exchange.Motion A w s.signal s.shift he) (ht : s.Test M.identity) :
    Outcome ν S p := by
  have hi : A.β < s.R.ξ := by
    rw [hβ]
    exact (lt_add_of_pos_right _ s.initial.A.power).trans s.initial.space
  obtain ⟨_,hm,_,_,H,hH,hB,_⟩ := step_of_centres hν hS hp s.R.reading.table 2
    s.R.reading.axis s.R.reading.station s.R.reading.positive s.R.reading.speed s.ready
    hl s.models s.covers A hi w he M ht
  exact ⟨hm,H,A.β,hH,A.power,hi.trans s.R.reading.table.unit,hB⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Requirement

/-! The physical tests on a deep visit use exactly the
frame used to define the mixed response on that visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed
open Peak Peak.Curvature
open Selection.Observation.Estimate.Discrete (vector)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable (s : Scene hν hS hp) (r : Rates)

abbrev Chart := Peak.Curvature.Chart (series ν S p) s.F s.O
  (fun P => -Equator.Quiet.Level.part hν hS hp P)

abbrev Correction := Peak.Correction (series ν S p) s.F s.O
  (fun P => -Equator.Quiet.Level.part hν hS hp P)
  (Selection.Observation.Estimate.Discrete.signal s.R.V) s.R.t₀

def Room (δ C₀ : ℝ) := Source.Room s.initial.g δ C₀ r.b r.b₄ r.b₂ r.b_f r.b_h r.b_x r.C

variable {s} {E : s.Correction} {χ : Cutoff} {γ : ℝ}

theorem valid {z : Sample} (hz : Sample.Valid E z) :
    s.Valid z := ⟨⟨hz.1.1,hz.2.1⟩,hz.2.2.1,hz.2.2.2.2⟩

theorem size_eq (hβ : E.β = s.initial.A.β) (z : Sample) : Sample.size E z = s.size z := by
  unfold Sample.size
  rw [hβ]
  rfl

theorem physical (hβ : E.β = s.initial.A.β) (G : Identity E χ γ)
    (he : G.diff = s.diff r) :
    Source.Physical ν s.vectors s.initial.X G r.b r.b₄ r.b₂ r.b_f r.b_h r.b_x r.C := by
  intro z _ _ _ w H u _ _ _ y _
  exact Eventually.of_forall fun i => by
    rw [he]
    dsimp only [H,w,Source.Lattice.frame,Source.Lattice.limits,atStep]
    rw [hβ]
    rfl

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

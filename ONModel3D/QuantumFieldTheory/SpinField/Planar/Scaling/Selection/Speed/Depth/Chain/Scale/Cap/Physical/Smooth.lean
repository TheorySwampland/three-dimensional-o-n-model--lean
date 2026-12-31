module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Physical

/-! Impose the smooth magnetic tests by decreasing the visit
tolerance before selecting the letter alphabet or the ternary depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Reference
open Letter.Packet.Field
open Equator.Law (dimension)
open Selection.Return.Local.Smooth (Available)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {δ : ℝ}

theorem tolerance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hδ : 0 < δ) :
    ∃ ε' ∈ Set.Ioc (0:ℝ) δ, ∀ {Q : FieldLaw 2}, Q ∈ clusterLaws ν S p →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {v : Model Q (dimension p Q) m A}
      (s : Stationary v) {ε : ℝ}, ε ≤ ε' → Meet.Restart.Tagged.Visits ν ε v.interior v.q →
      Available s.setup := by
  obtain ⟨u,hu,ha⟩ := Return.Local.Smooth.physical hν hS hp hw
  refine ⟨min δ u,⟨lt_min hδ hu,min_le_left _ _⟩,?_⟩
  intro Q hQ A _ _ _ _ m v s ε hε h
  exact ha s.setup hQ (Letter.Packet.relax h (hε.trans (min_le_right _ _))) s.inner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

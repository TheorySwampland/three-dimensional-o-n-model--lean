module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction

/-! Local identifications suffice for the eigenvalue relation of a
calibrated seed. Read the step of the seed by its finite projections,
then apply the finite-word coordinate identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

open Spectrum (Admitted)
open Carrier.Balance (FixedOn NormLE)
open Carrier.Contact (model_positive)

variable {V : Hilbert v.q} {n a k t r : ℕ} {C D : ℝ}

open Tier (lo)
open Selection.Letter.Packet.Field.Plane (partialSum partial_eq)

variable {f : Frame (base v) F} {N : ℕ} {A₀ B c R : ℝ}
    {u : f.Coordinates a N C} {z : F}

/-- Identify the physical coordinate system by all its finite
low-energy readings. The second clause excludes the vacuum. -/
structure Match (u : f.Coordinates a N C) where
  probe : ∀ {d : ℝ}, d ≤ 3 → ∀ {w : space Q Δ}, w ∈ fixedEigen v.system v.orthogonal d →
    Observation v d w → F →L[ℝ] ℝ
  readable : ∀ {d : ℝ} (hd : d ≤ 3) {w : space Q Δ}
    (hw : w ∈ fixedEigen v.system v.orthogonal d) (o : Observation v d w)
    {n V}, Admitted (base v) V → FixedOn (base v).strict n V →
      Observes o V (probe hd hw o (u.read n V))
  separates : ∀ z, ‖z‖ = 1 → ∃ d : ℝ, ∃ hd : d ≤ 3, ∃ w : space Q Δ,
    ∃ hw : w ∈ fixedEigen v.system v.orthogonal d, ∃ o : Observation v d w,
      probe hd hw o z ≠ 0

theorem Match.zero (h : Match u) (ha : Admitted (base v) V)
    (hn : FixedOn (base v).strict n V) (hz : u.read n V = 0) : Zero v V := by
  intro d hd w hw o
  have he := h.readable hd hw o ha hn
  rwa [hz,map_zero] at he

theorem Match.seed (h : Match u) (hd : d ≤ 3) (hw : w ∈ fixedEigen v.system v.orthogonal d)
    (o : Observation v d w) (z : F) : Observes o (f.seed z) (h.probe hd hw o z) := by
  have he := h.readable hd hw o (u.admitted z) (u.support z)
  rwa [u.right] at he

theorem Match.measure (h : Match u) (hd : d ≤ 3) (hw : w ∈ fixedEigen v.system v.orthogonal d)
    (o : Observation v d w) {b : ℝ} (ha : Admitted (base v) V) (ho : Observes o V b) :
    Tendsto (fun n => h.probe hd hw o (u.observe V n)) atTop (𝓝 b) := by
  obtain ⟨X,rfl,rfl⟩ := ho
  have hs := (o.controlled.read_sum X).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  refine hs.congr fun n => ?_
  have hl : (partialSum v X (n+1)).val = lo (base v).strict n X.val := partial_eq v X (n+1)
  obtain ⟨Y,hY,hy⟩ := h.readable hd hw o (ha.localize n) (Spectrum.cut_fixed (base v) n X.val)
  have he : Y = partialSum v X (n+1) := Subtype.ext (hY.trans hl.symm)
  rw [he,partialSum,map_sum] at hy
  exact hy

theorem Match.eigen (h : Match u) (ht : u.Updates)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : Eigen f := by
  intro z hz
  obtain ⟨d,hd,w,hw,o,ho⟩ := h.separates z hz
  refine ⟨d,hd,w,hw,o,h.probe hd hw o,ho,h.seed hd hw o,fun y => ?_⟩
  have hl := Selection.Letter.Packet.Field.Low.lowest (v := v) hν hS hp hQ hd hw
  exact tendsto_nhds_unique (((h.probe hd hw o).continuous.tendsto _).comp (ht y))
    (h.measure hd hw o (u.admitted y).step ((h.seed hd hw o y).step hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end

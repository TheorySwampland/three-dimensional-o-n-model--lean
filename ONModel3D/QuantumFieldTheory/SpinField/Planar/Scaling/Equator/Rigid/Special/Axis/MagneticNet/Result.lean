module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Physical

/-! The physical net of every critical cluster law has wedge kinematics.
Quiet windows therefore exist, and the critical field has a conformal
inversion patch. Only the free critical state and its raw field enter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian StatisticalMechanics
open Loop.Time
open Selection.Speed (spacing)
open UniqueCFT.Modular.Inclusion (Kinematics)
open Planar.Recovery.Plane (Realization)
open Equator.Quiet (centres width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hp in
/-- Every law passes to a physical grid with maximal magnetic multipliers and separating frames. -/
theorem framed (Q : FieldLaw 2) : Framed hν hS p Q :=
  (Lower.Frame.separated hν hS hp Q).framed hν hS

section Grid

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π X fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n))
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

include r hp in
/-- Wedge kinematics of the physical net on every realizing grid. -/
theorem grid_kinematics :
    Nonempty (Kinematics (Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he)) :=
  physical_kinematics r hν hS ha hl hn hu hW ht he hp
    (Recovery.Plane.Arm.Magnetic.magnetic r hν hS ha hl hn hu hW ht he)
    (Lower.Frame.physical r hν hS ha hl hn hu hW ht he hp)

end Grid

include hν hS hp

/-- The strip rate is bounded by the straight arms at late times. -/
theorem critical_late {α b M : ℝ} (ha : α ∈ Set.Ioo (0:ℝ) (1/64)) :
    Lower.Late (Plane.entropy ν) α b M :=
  late hν hS hp (fun Q _ => framed hν hS hp Q) ha

/-- The angular tables controlling quiet windows exist for the critical state. -/
theorem critical_ready :
    ∃ (α b c : ℝ) (T : ℕ → ℝ) (C γ : ℝ), Ready (Plane.entropy ν) α b c T C γ :=
  ready hν hS hp fun Q _ => framed hν hS hp Q

/-- A nonzero subsequential limit of the critical field is scale covariant with a local inversion patch. -/
theorem critical_patch : ConformalFieldTheory.HasPatch ν S :=
  patch_of_separated hν hS hp fun Q _ => Lower.Frame.separated hν hS hp Q

/-- A divergence spectrum of the response is the only remaining input for conformal quiet centres. -/
theorem critical_centres {R : FieldLaw 2 → ℝ} {α b c γ C : ℝ} {T : ℕ → ℝ}
    (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hc : ContinuousOn R (clusterLaws ν S p))
    (hz : ∀ Q ∈ clusterLaws ν S p, 0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p))
    (hd : ∀ Q ∈ clusterLaws ν S p, Diverges hν hS p R Q) :
    centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (Loop.Time.potential (Plane.entropy ν) α b) c) T (width 2048) ⊆
        primaryLaws ν S p :=
  quiet_centres_primary hν hS hp hr (fun Q _ => framed hν hS hp Q) hc hz hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

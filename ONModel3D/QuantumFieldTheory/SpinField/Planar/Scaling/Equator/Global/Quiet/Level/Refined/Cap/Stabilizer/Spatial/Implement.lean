module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Test

/-! Choose physical rotations on the same vacuum grid whose restriction to every magnetic vector is the rotation of the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt boostAt_eq)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {c Δ : ℝ}
    (r : Realization ρ ν.toMeasure Q π X
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "T" => translation hν hv (ht.mono_left hu)

open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open UniqueCFT.Modular (unitary_vacuum)

theorem implement (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics G) :
    ∃ W, Dilation.Space G T W ∧
      ∀ (θ : ℝ) (y : space Q), W θ (J y) = J ((turn_keeps hν hS hp hQ θ).act y) := by
  obtain ⟨M,Y,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  obtain ⟨D,I,-,hL,-,-,N,hN⟩ := MagneticNet.on_grid r hν hS ha hl hu hv ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  have hΩ := translation_vacuum hν hv (ht.mono_left hu)
  have hs := MagneticNet.Null.spectrum hν hv (ht.mono_left hu)
  have hb := (MagneticNet.Null.translate g.covariant hΩ hs).1
  have hrot (θ : ℝ) : ∃ W, Implements G T (UniqueCFT.Cap.rotate θ) W ∧
      ∀ y : space Q, W (J y) = J ((turn_keeps hν hS hp hQ θ).act y) := by
    obtain ⟨W,R,hW,hR,hJ⟩ := exists_rotation D hA hw hM hL (MagneticNet.Swap.implements g)
      (LinearIsometryEquiv.ext (Equator.Loop.Time.Lower.Symmetry.Flip.swap.shift_twice hν hv
        (ht.mono_left hu))) (fun r hr => by
        refine ⟨?_,hb r hr,K.boost_image r hr,fun _ => Turn.isOpen_boost_image hr⟩
        have h := unitary_vacuum g.surface.base.1 g.surface.base.2 (Real.log r)
        rwa [← boostAt_eq g.surface.base] at h) θ
    refine ⟨W,hW,fun y => ?_⟩
    obtain ⟨e,rfl⟩ := MagneticNet.magnetic_surjective r hν hS ha hl hn hu (nested_le U hv) ht he
      hp hQ hM N hr had hw I hN y
    rw [sector_turn r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hM N hr had hw I hN
      (turn_keeps hν hS hp hQ θ) hR e]
    exact (hJ e).symm
  choose W hW hj using hrot
  exact ⟨W,⟨g.covariant,hΩ,hs,hW⟩,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end

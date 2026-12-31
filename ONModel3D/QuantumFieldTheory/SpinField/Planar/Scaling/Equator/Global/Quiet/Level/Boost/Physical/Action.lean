module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Physical.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Physical.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Result

/-! Apply the physical implementation to the entire family of compact source vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical


open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Light.Plane (nested_le rectangle localNet localNet_mono)
open Rigid.Special.Axis.Trace (actual_grid)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Cap (rotate)

set_option maxHeartbeats 1200000 in
theorem actions (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    (y : ℕ → Planar.Recovery.Plane.space Q)
    (hf : ∀ θ n, (turn_keeps hν hS hp hQ θ).act (y n) = y n)
    (hs : ∀ n, Fold.Separates P₀ (j₀ (y n))) :
    ∃ J : Fold.Joint P₀ (fun n => j₀ (y n)),
      (∀ s, J.accepts (boost (Real.exp s)) (Stride.axis P₀ s)) ∧
      ∀ θ, ∃ V, J.accepts (rotate θ) V ∧ ∀ n, V (j₀ (y n)) = j₀ (y n) := by
  obtain ⟨M,Y,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  obtain ⟨D,I,-,hL,-,-,N,hN⟩ := MagneticNet.on_grid r hν hS ha hl hu hv ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  have sur := MagneticNet.magnetic_surjective r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hM N
    hr had hw I hN
  let R := (j₀).comp I
  have hR (n) : j₀ (y n) ∈ Set.range R := by
    obtain ⟨x,hx⟩ := sur (y n)
    exact ⟨x,congrArg j₀ hx⟩
  refine ⟨joint hr R hR hs,axis D hA hw hM hL K,fun θ => ?_⟩
  have hv' := translation_vacuum hν hv htU
  have hb := (MagneticNet.Null.translate g.covariant hv' (MagneticNet.Null.spectrum hν hv htU)).1
  obtain ⟨V,Z,hV,hZ,hJ⟩ := exists_rotation D hA hw hM hL (MagneticNet.Swap.implements g)
    (LinearIsometryEquiv.ext (Equator.Loop.Time.Lower.Symmetry.Flip.swap.shift_twice hν hv htU))
    (fun r hr => by
      refine ⟨?_,hb r hr,K.boost_image r hr,fun _ => Turn.isOpen_boost_image hr⟩
      have h := unitary_vacuum g.surface.base.1 g.surface.base.2 (Real.log r)
      rwa [← boostAt_eq g.surface.base] at h) θ
  refine ⟨V,⟨⟨(rotate θ).continuous,hV.open_map,hV.image⟩,Z,hZ,hJ⟩,fun n => ?_⟩
  obtain ⟨e,hx⟩ := sur (y n)
  have ha' := sector_turn r hν hS ha hl hn hu (nested_le U hv) ht he hp hQ hM N
    hr had hw I hN (turn_keeps hν hS hp hQ θ) hZ e
  rw [hx,hf] at ha'
  conv_rhs => rw [ha']
  rw [← hx]
  exact (hJ e).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical
end

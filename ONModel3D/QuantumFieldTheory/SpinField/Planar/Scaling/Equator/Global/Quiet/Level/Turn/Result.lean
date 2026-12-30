module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical

/-! The source states are invariant under rotations of the plane. A rotation of
the physical net is a word of boosts, it acts on the magnetic sector as the
rotation of the field, and the source does not see this rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open Equator.Loop.Time
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Light.Plane (nested_le)
open Selection.Speed (spacing)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

section Planar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : Motion H}

theorem develop_turn (a : Circle) (A : Set ℂ) :
    UniqueCFT.GNS.Spectrum.SpatialRotation.turn a '' develop (rotation a ⁻¹' A) = develop A := by
  have h (p : Point) : UniqueCFT.Geometry.Pulse.shadow (UniqueCFT.GNS.Spectrum.SpatialRotation.turn a p) =
      rotation a '' UniqueCFT.Geometry.Pulse.shadow p := by
    rw [UniqueCFT.Geometry.Pulse.shadow,UniqueCFT.Geometry.Pulse.shadow,
      UniqueCFT.GNS.Spectrum.SpatialRotation.position_turn,
      UniqueCFT.GNS.Spectrum.SpatialRotation.time_turn]
    exact ((rotation a).toIsometryEquiv.image_closedBall _ _).symm
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change UniqueCFT.Geometry.Pulse.shadow _ ⊆ A
    rw [h]
    exact image_subset_iff.mpr hp
  · intro hq
    obtain ⟨p,rfl⟩ := (UniqueCFT.GNS.Spectrum.SpatialRotation.turn a).surjective q
    refine ⟨p,?_,rfl⟩
    change UniqueCFT.Geometry.Pulse.shadow _ ⊆ A at hq
    rw [h] at hq
    exact image_subset_iff.mp hq

/-- A vector fixed by a rotation of the net is rotation invariant. -/
theorem planar_turn {ξ : H} (θ : ℝ) (hV : Implements G T (rotate θ) V) (hξ : V ξ = ξ) :
    PlanarMap ξ (planeNet G.net) (planeNet G.net) (rotation (Circle.exp (-θ))) := by
  refine ⟨V⁻¹,(congrArg V.symm hξ.symm).trans (V.symm_apply_apply ξ),fun A ho _ => ?_⟩
  have hu := ho.preimage (rotation (Circle.exp (-θ))).continuous
  have hh := hV.image _ (isOpen_develop hu)
  rw [show rotate θ '' develop (rotation (Circle.exp (-θ)) ⁻¹' A) = develop A from develop_turn _ A] at hh
  rw [planeNet_open _ hu,planeNet_open _ ho,← hh,conjugate_inv]

end Planar

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

/-- The source states are invariant under rotations about the origin. -/
theorem turns (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P Turns := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR T a
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  obtain ⟨θ,rfl⟩ : ∃ θ : ℝ, Circle.exp (-θ) = a :=
    ⟨-Complex.arg a,by rw [neg_neg]; exact Circle.exp_arg a⟩
  obtain ⟨M,Y,hM,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  let g := Trace.actual_grid hν hS ha hl hz hu hW ht he
  obtain ⟨D,I,-,hL,-,-,N,hN⟩ := MagneticNet.on_grid r hν hS ha hl hu hW ht he
    g.generation.generated g.cyclic hp hM hr had hA hw
  have hv := translation_vacuum hν hW (ht.mono_left hu)
  have hb := (MagneticNet.Null.translate g.covariant hv (MagneticNet.Null.spectrum hν hW (ht.mono_left hu))).1
  obtain ⟨V,R,hV,hR',hJ⟩ := exists_rotation D hA hw hM hL (MagneticNet.Swap.implements g)
    (LinearIsometryEquiv.ext (Equator.Loop.Time.Lower.Symmetry.Flip.swap.shift_twice hν hW (ht.mono_left hu))) (fun r hr => by
      refine ⟨?_,hb r hr,K.boost_image r hr,fun _ => Turn.isOpen_boost_image hr⟩
      have h := unitary_vacuum g.surface.base.1 g.surface.base.2 (Real.log r)
      rwa [← boostAt_eq g.surface.base] at h) θ
  refine planar_turn (T := translation hν hW (ht.mono_left hu)) θ hV ?_
  let h := turn_keeps hν hS hp hP θ
  obtain ⟨e,hx⟩ := MagneticNet.magnetic_surjective r hν hS ha hl hz hu (nested_le U hW) ht he hp hP hM N
    hr had hw I hN (Sphere.source hν hS hp hP hs T)
  have hf := sector_turn r hν hS ha hl hz hu (nested_le U hW) ht he hp hP hM N hr had hw I hN h hR' e
  rw [hx,source_turn h hν hS hp hP hs T] at hf
  change V (Recovery.Plane.Embedding.j r hν hS ha hl hz hu (nested_le U hW) ht he
    (Sphere.source hν hS hp hP hs T)) = Recovery.Plane.Embedding.j r hν hS ha hl hz hu (nested_le U hW)
      ht he (Sphere.source hν hS hp hP hs T)
  conv_rhs => rw [hf]
  rw [← hx]
  exact (hJ e).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

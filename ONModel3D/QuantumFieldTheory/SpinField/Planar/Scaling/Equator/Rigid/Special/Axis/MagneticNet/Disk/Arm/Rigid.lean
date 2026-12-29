module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface
import UniqueCFT.Geometry.Pulse.PlaneShift
import UniqueCFT.Conformal.Cap.Rotate

/-! The physical rotations and translations induce rigid changes of planar window coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk

open Set UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (plane time_plane position_plane shadow develop mem_shadow
  shifted_develop isOpen_develop)
open UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.Pulse (RailMotion planeNet planeNet_open)
open UniqueCFT.Entropy.Sweep (PlanarRigid)
open UniqueCFT.Modular.Table (translation translate_eq)

private theorem turn_plane (a : Circle) (z : ℂ) :
    SpatialRotation.turn a (plane z) = plane (rotation a z) := by
  rw [SpatialRotation.coordinates, time_plane, position_plane]
  simp [ofSpaceTime, plane]

private theorem turn_develop (a : Circle) (D : Set ℂ) :
    SpatialRotation.turn a '' develop D = develop (rotation a '' D) := by
  have hmem (p : Point) (z : ℂ) :
      rotation a z ∈ shadow (SpatialRotation.turn a p) ↔ z ∈ shadow p := by
    rw [mem_shadow, mem_shadow, ← turn_plane, ← SpatialRotation.spacelike_turn]
  ext q
  obtain ⟨p, rfl⟩ := (SpatialRotation.turn a).surjective q
  constructor
  · rintro ⟨x, hx, hxp⟩
    obtain rfl := (SpatialRotation.turn a).injective hxp
    intro y hy
    obtain ⟨z, rfl⟩ := (rotation a).surjective y
    exact ⟨z, hx ((hmem _ _).mp hy), rfl⟩
  · intro hp
    refine ⟨p, fun z hz => ?_, rfl⟩
    obtain ⟨y, hy, he⟩ := hp ((hmem _ _).mpr hz)
    exact (rotation a).injective he ▸ hy

private theorem shift_develop_image (v : ℂ) (D : Set ℂ) :
    (fun p => p + plane v) '' develop D = develop ((fun z => z + v) '' D) := by
  let E := (fun z => z + v) '' D
  have he : (fun z => z + v) ⁻¹' E = D := by ext z; simp [E]
  rw [← show shifted (plane v) (develop E) = develop D by rw [shifted_develop, he]]
  change (Homeomorph.addRight (plane v)) '' ((Homeomorph.addRight (plane v)) ⁻¹' develop E) = _
  exact (Homeomorph.addRight (plane v)).surjective.image_preimage _

private theorem rigid_preimage (a : Circle) (v : ℂ) (D : Set ℂ) :
    (fun z => rotation a z - v) ⁻¹' D = rotation a⁻¹ '' ((fun z => z + v) '' D) := by
  ext z
  constructor
  · intro hz
    refine ⟨rotation a z, ⟨rotation a z - v, hz, sub_add_cancel _ _⟩, ?_⟩
    rw [← rotation_symm, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    change rotation a (rotation a⁻¹ (x + v)) - v ∈ D
    rwa [← rotation_symm, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_right]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H}

theorem planar_rigid (K : Kinematics G) (R : RailMotion G.net G.vacuum 0)
    (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum) :
    PlanarRigid G.vacuum (planeNet G.net) := by
  intro a v
  obtain ⟨V, hV, hrot⟩ := Margin.rotations K R
  let θ := -(Complex.arg (↑a⁻¹ : ℂ))
  have he : UniqueCFT.Cap.rotate θ = SpatialRotation.turn a⁻¹ := by
    rw [UniqueCFT.Cap.rotate, show -θ = Complex.arg (↑a⁻¹ : ℂ) by exact neg_neg _, Circle.exp_arg]
  refine ⟨V θ * translation T (plane v), ?_, ?_⟩
  · change V θ (T.op (plane v) G.vacuum) = G.vacuum
    rw [hv, hV]
  · intro D hd _
    have hd' : IsOpen ((fun z => rotation a z - v) ⁻¹' D) :=
      hd.preimage ((rotation a).continuous.sub continuous_const)
    have hshift : IsOpen ((fun z => z + v) '' D) := (Homeomorph.addRight v).isOpenMap D hd
    rw [planeNet_open _ hd', planeNet_open _ hd, conjugate_mul, translate_eq ht,
      shift_develop_image, hrot _ _ (isOpen_develop hshift), he, turn_develop, rigid_preimage]

open Filter MeasureTheory Collision NonGaussian Equator.Loop.Time
open Light.Plane (origin localNet nested_le)
open Recovery.Plane.Cone.Physical (translation_vacuum)

variable {ν : State} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t U atTop}

theorem grid_rigid (g : Trace.Grid hν hW ht) (K : Kinematics g.surface) :
    PlanarRigid (origin hν (nested_le U hW) ht) (localNet hν (nested_le U hW) ht) := by
  intro a v
  obtain ⟨V, hV, he⟩ := planar_rigid K g.rail g.covariant (translation_vacuum hν hW ht) a v
  refine ⟨V, hV, fun D hD hb => ?_⟩
  have hD' : IsOpen ((fun z => rotation a z - v) ⁻¹' D) :=
    hD.preimage ((rotation a).continuous.sub continuous_const)
  rw [← g.plane hD, ← g.plane hD']
  exact he D hD hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Joint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The one-particle spectral space embeds into the reflection space of
the full magnetic field. Its value on every delayed point is fixed by
the original probe amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding

open Critical Collision NonGaussian QFTInfra.Foundation MeasureTheory
open Critical.Rotation (EnergyPoint Positive point mirrorPair)
open NonGaussian.Harmonic.Spectrum (Law place place_time)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse_reflect)
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {M : MomentFamily 2} {σ : Measure EnergyPoint}

def single (z : Site) : Config 2 1 := fun _ => place z.1 z.2

theorem single_positive (z : Site) : Positive 0 (single z) :=
  ⟨fun _ => by rw [single, place_time]; exact z.1.property, fun _ _ _ => Subsingleton.elim _ _⟩

def spin (h : Rotation.Reflected M (coordinateFieldMirror 0)) (c : ℝ) (z : Site) :
    h.gram.Space :=
  (c : ℂ) • point h (fun _ : Fin 1 => 0) (single z)

theorem separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (z w : Site) :
    Magnetic.kernel Q 2 ![0, 0] (mirrorPair 0 (single z) (single w)) =
      spatial Q (place (w.1.val + z.1.val) (w.2 - z.2)) := by
  let X := (coordinateFieldMirror 0).reflect (place z.1 z.2)
  let Y := place w.1 w.2
  let Z := place (w.1.val + z.1.val) (w.2 - z.2)
  have he : X - Y = -Z := by
    unfold X Y Z place
    rw [map_add, map_smul, (Rotation.axis_forward 0).reflected,
      coordinatePacketTransverse_reflect, map_sub]
    module
  have hn : Z ≠ 0 := by
    intro h
    have hi := congrFun h 0
    rw [Pi.zero_apply] at hi
    exact (add_pos w.1.property z.1.property).ne' ((place_time _ _).symm.trans hi)
  have hxy : X ≠ Y := sub_ne_zero.mp (by rw [he]; exact neg_ne_zero.mpr hn)
  have hpair : mirrorPair 0 (single z) (single w) = ![X, Y] := by
    funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · obtain rfl := Subsingleton.elim j 0
      rfl
    obtain rfl := Subsingleton.elim j 0
    rfl
  change _ = spatial Q Z
  rw [hpair, radial hν hS hp hQ hxy, spatial, radial hν hS hp hQ hn, he, sub_zero]
  simp [Interaction.radius]

theorem reflect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hσ : Law (spatial Q) σ) :
    ∃ (M : MomentFamily 2) (K : Rotation.Kernel 2) (c : ℝ) (_ : 0 < c)
      (hr : Rotation.JointMirrors M) (_ : Rotation.ChartDensity M K),
      (∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ Rotation.chart n →
        Magnetic.kernel Q n l X = c ^ n * K n l X) ∧
      ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space,
        ∀ z, J (packet hσ z) = spin (hr.axis 0) c z := by
  obtain ⟨M,K,c,hc,hr,hd,hK⟩ := joint_chart hν hS hp hQ
  refine ⟨M,K,c,hc,hr,hd,hK,?_⟩
  have hs : SameGram (packet hσ) (spin (hr.axis 0) c) := by
    intro z w
    let a : Fin 1 → Fin 2 := fun _ => 0
    have ha : Fin.append a a = ![0, 0] := by
      funext i
      refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
      · obtain rfl := Subsingleton.elim j 0
        rfl
      obtain rfl := Subsingleton.elim j 0
      rfl
    have hz := single_positive z
    have hw := single_positive w
    erw [packet_inner, ← separated hν hS hp hQ,
      hK 2 ![0,0] _ (hz.pair hw), spin, spin, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    erw [hd.point_gram _ a a hz hw, ha]
    push_cast
    ring
  exact ⟨hs.isometry (packet_total hσ), hs.isometry_apply (packet_total hσ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Embedding
end

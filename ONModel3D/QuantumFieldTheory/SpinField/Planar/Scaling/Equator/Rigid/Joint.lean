module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The point at depth d/2 and its translate represent a spatially
varying two-point function at delay d. The scalar in the point vector
is the actual conversion from box normalization to probe normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane mirrorPair point Positive coefficient)
open NonGaussian.Harmonic.Spectrum (place place_time)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

def spatial (μ : FieldLaw 2) (X : Point 2) := Magnetic.kernel μ 2 ![0, 0] ![X, 0]

theorem spatial_radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    Harmonic.Spectrum.Radial (spatial μ) := by
  intro X
  by_cases hx : X = 0
  · subst X
    simp [Harmonic.Magnetic.length, axisPoint]
  have he := radial hν hS hp hμ hx
  rw [sub_zero, radius_eq_length] at he
  exact he

private theorem mirror_geometry {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (y : Plane) :
    let X := (d / 2) • Rotation.axis 0
    let Y := X + place t y
    let P := fun _ : Fin 1 => X
    let Q := fun _ : Fin 1 => Y
    mirrorPair 0 P Q = ![-X, Y] ∧ -X ≠ Y ∧
      Interaction.radius (-X - Y) = Harmonic.Magnetic.length (place (d + t) y) := by
  intro X Y P Q
  have hw : (coordinateFieldMirror 0).reflect X = -X := by
    unfold X
    rw [map_smul, (Rotation.axis_forward 0).reflected, smul_neg]
  have he : -X - Y = -place (d + t) y := by
    unfold Y X place
    module
  have hu : -X ≠ Y := sub_ne_zero.mp (by
    rw [he]
    apply neg_ne_zero.mpr
    intro h
    have h' := congrFun h 0
    rw [place_time, Pi.zero_apply] at h'
    linarith)
  refine ⟨?_, hu, ?_⟩
  · funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · obtain rfl := Subsingleton.elim j 0
      exact hw
    obtain rfl := Subsingleton.elim j 0
    rfl
  · rw [he, ← radius_eq_length]
    simp [Interaction.radius]

theorem joint_energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ σ : Measure EnergyPoint, Harmonic.Spectrum.Law (spatial μ) σ := by
  obtain ⟨M, K, c, _, hr, hd, hK⟩ := joint_chart hν hS hp hμ
  have hs := spatial_radial hν hS hp hμ
  apply Harmonic.Spectrum.undelay
  intro d hdp
  let X := (d / 2) • Rotation.axis 0
  let P : Config 2 1 := fun _ => X
  have hP : Positive 0 P :=
    ⟨fun _ => by simp [P, X, Rotation.axis, hdp], fun _ _ _ => Subsingleton.elim _ _⟩
  let a : Fin 1 → Fin 2 := fun _ => 0
  let v := (c : ℂ) • point (hr.axis 0) a P
  obtain ⟨ρ, hρ⟩ := Packet.exists_measure (hr.axis 0) v
  refine ⟨ρ, hρ.in_cone hr, ?_⟩
  intro t ht y
  let Y := X + place t y
  let Q : Config 2 1 := fun _ => Y
  have hQ : Positive 0 Q := hP.shift (w := place t y) (by rw [place_time]; exact ht)
  have hv := hK _ (Fin.append a a) _ (hP.pair hQ)
  have hw : Fin.append a a = ![0, 0] := by funext j; fin_cases j <;> rfl
  obtain ⟨hx, hn, he⟩ := mirror_geometry hdp ht y
  change mirrorPair 0 P Q = ![-X, Y] at hx
  have hu : Magnetic.kernel μ 2 ![0, 0] (mirrorPair 0 P Q) = spatial μ (place (d + t) y) := by
    rw [hx, radial hν hS hp hμ hn, he, hs (place (d + t) y)]
    rfl
  erw [hw, hu] at hv
  rw [hρ.coeff _ ht, coefficient]
  unfold v
  rw [map_smul, hd.point_translate _ a hP t ht y, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  change (c : ℂ) * (c * ⟪point (hr.axis 0) a P, point (hr.axis 0) a Q⟫_ℂ) = _
  erw [hd.point_gram _ a a hP hQ, hw, hv]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

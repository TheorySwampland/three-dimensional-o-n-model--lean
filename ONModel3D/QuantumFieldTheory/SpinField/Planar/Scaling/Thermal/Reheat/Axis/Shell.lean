module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Ceiling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Module

/-! Resolve the heated spectrum into a positive mixture of mass
shells. The vector in the reflected space uses the moving chart's
physical normalization, fixed before any spectral window is selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (EnergyPoint mirrorPair point coefficient)
open NonGaussian.Harmonic.Spectrum (place place_time Yukawa)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Equator.Rigid (axialSpectrum shell line_decay energy_from_mass)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}

private theorem mirror {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (y : Critical.Rotation.Plane) :
    let X := (d/2) • Rotation.axis 0
    let Y := X + place t y
    let A := fun _ : Fin 1 => X
    let B := fun _ : Fin 1 => Y
    mirrorPair 0 A B = ![-X,Y] ∧ -X ≠ Y ∧
      Interaction.radius (-X-Y) = Harmonic.Magnetic.length (place (d+t) y) := by
  intro X Y A B
  have hm : (coordinateFieldMirror 0).reflect X = -X := by
    unfold X
    rw [map_smul,(Rotation.axis_forward 0).reflected,smul_neg]
  have he : -X-Y = -place (d+t) y := by unfold Y X place; module
  refine ⟨?_,sub_ne_zero.mp ?_,?_⟩
  · funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · obtain rfl := Subsingleton.elim j 0
      exact hm
    obtain rfl := Subsingleton.elim j 0
    rfl
  · rw [he]
    apply neg_ne_zero.mpr
    intro h
    have hv := congrFun h 0
    rw [place_time,Pi.zero_apply] at hv
    exact (add_pos_of_pos_of_nonneg hd ht).ne' hv
  rw [he,← radius_eq_length]
  simp [Interaction.radius]

theorem joint (hS : IsRawField S) (hP : P ∈ family S) :
    ∃ σ : Measure EnergyPoint, Harmonic.Spectrum.Law (Equator.Rigid.spatial P) σ := by
  obtain ⟨M,K,c,_,hr,hd,hK⟩ := chart hS hP
  have hs := spatial_radial hS hP
  apply Harmonic.Spectrum.undelay
  intro d hp
  let X := (d/2) • Rotation.axis 0
  let A : Config 2 1 := fun _ => X
  have hA : Rotation.Positive 0 A :=
    ⟨fun _ => by simp [A,X,Rotation.axis,hp],fun _ _ _ => Subsingleton.elim _ _⟩
  let a : Fin 1 → Fin 2 := fun _ => 0
  let v := (c:ℂ) • point (hr.axis 0) a A
  obtain ⟨ρ,hρ⟩ := Equator.Rigid.Packet.exists_measure (hr.axis 0) v
  refine ⟨ρ,hρ.in_cone hr,?_⟩
  intro t ht y
  let Y := X + place t y
  let B : Config 2 1 := fun _ => Y
  have hB : Rotation.Positive 0 B := hA.shift (w := place t y) (by rw [place_time]; exact ht)
  have hv := hK _ (Fin.append a a) _ (hA.pair hB)
  have hw : Fin.append a a = ![0,0] := by funext j; fin_cases j <;> rfl
  obtain ⟨hx,hn,he⟩ := mirror hp ht y
  change mirrorPair 0 A B = ![-X,Y] at hx
  have hu : Equator.Magnetic.kernel P 2 ![0,0] (mirrorPair 0 A B) =
      Equator.Rigid.spatial P (place (d+t) y) := by
    rw [hx,radial hS hP hn,he,hs (place (d+t) y)]
    rfl
  erw [hw,hu] at hv
  rw [hρ.coeff _ ht,coefficient]
  unfold v
  rw [map_smul,hd.point_translate _ a hA t ht y,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]
  change (c:ℂ) * (c * ⟪point (hr.axis 0) a A,point (hr.axis 0) a B⟫_ℂ) = _
  erw [hd.point_gram _ a a hA hB,hw,hv]
  push_cast
  ring

theorem shells (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hP : P ∈ family S) :
    ∃ m : Measure ℝ, Yukawa (Equator.Rigid.spatial P) m ∧ axialSpectrum P = shell m := by
  obtain ⟨_,hσ⟩ := joint hS hP
  have hm := hσ.mixture (spatial_radial hS hP)
    (line_decay (strict (hg.orbit hη hc hC hS hP).strict))
  exact ⟨_,hm,(physical hS hg hη hc hC hP).unique (energy_from_mass hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

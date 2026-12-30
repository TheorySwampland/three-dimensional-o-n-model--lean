module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-! Prepare a finite letter table calibrated on the entire chosen energy
band. Its radial error decays with the cutoff of that band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Meet.Reading Stress Finset
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Stress.Insertion.Radial (Eigen flow_symm UnitRadius band_mono)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

local notation "G" => magneticExtension (normalizedKernel Q)

open Meet.Restart.Layer (supported_regular)
open Stress.Insertion.Radial (flow)

/-- A finite table with all radial readings through a prescribed cutoff fixed. -/
structure CubicTest (v : Model Q Δ m A) (T : ℝ) (x : space Q Δ) where
  n : ℕ
  f : (↥(box n) → A) → ℝ
  high : (v.cylinder f).read v.system - ((Model.ball n).val^3)⁻¹ • x ∈ (Band.cut Q Δ T)ᗮ

theorem finite_match (V : Band.Spectrum s T) (j : Fin r) :
    Nonempty (CubicTest v T (s.vector j)) := by
  have h := (mem_eigen.mp (s.mode j).1).band
  obtain ⟨n,f,hf⟩ := V.inside _ (band_mono V.cutoff h)
  let c := ((Model.ball n).val^3)⁻¹
  have he : (v.cylinder (c • f)).vector v.system = c • (v.cylinder f).vector v.system :=
    Subtype.ext (map_smul (Plane.Lift.table v n) c f)
  refine ⟨⟨n,c • f,?_⟩⟩
  rw [Annulus.Local.read,he,map_smul,← smul_sub]
  exact (Band.cut Q Δ T)ᗮ.smul_mem c hf

namespace CubicTest

variable {x : space Q Δ} (u : CubicTest v T x)

def letter : regular v.fixed :=
  ⟨_,supported_regular v.fixed (N := u.n+1)
    ((Orbit.source v.fixed).localize_expand (T := box u.n) (Subset.refl _) u.f)⟩

theorem coordinate (hx : Eigen G Δ 3 x) (i : Band.ModeIndex Q Δ T) :
    Band.readings v T u.letter i = ⟪x,Band.modeVector v T i⟫ := by
  have h := (Band.cut Q Δ T).inner_left_of_mem_orthogonal
    ((Band.modeFrame v T).basis i).property u.high
  rw [inner_sub_left,real_inner_smul_left,sub_eq_zero] at h
  rw [Band.readings_local v T (x := u.letter) (f := u.f) rfl]
  change _ * ⟪(v.cylinder u.f).read v.system,((Band.modeFrame v T).basis i).val⟫ = _
  rw [h]
  by_cases hi : Band.modeDegree v T i = 3
  · rw [hi,Real.rpow_ofNat,mul_inv_cancel_left₀ (pow_ne_zero 3 (Model.ball u.n).property.ne')]
  have ho := degree_orthogonal v.system hx ((Band.modeFrame v T).law i) hi
  change _ * (_ * ⟪x,Band.modeVector v T i⟫) = _
  rw [ho,mul_zero,mul_zero]

theorem readings_eq (V : Band.Spectrum s T) (j : Fin r) (u : CubicTest v T (s.vector j)) :
    Band.readings v T u.letter = Band.readings v T (p.ordinary w j) := by
  funext i
  rw [u.coordinate (mem_eigen.mp (s.mode j).1),cubic_coordinate p w V]

theorem transport (hx : Eigen G Δ 3 x) (hT : 0 ≤ T)
    (R : Spacing) (hr : (Model.ball u.n).val ≤ R.val) :
    let t := (Model.ball u.n).val / R.val
    ‖flow G Δ t ((v.cylinder u.f).read v.system) - (R.val^3)⁻¹ • x‖ ≤
      t^T * ‖(v.cylinder u.f).read v.system - ((Model.ball u.n).val^3)⁻¹ • x‖ := by
  intro t
  have hp := (Model.ball u.n).property
  have ht : UnitRadius t := ⟨div_pos hp R.property,(div_le_one R.property).mpr hr⟩
  have h := Multiple.Expansion.orthogonal_decay v.system.geometry.conformal
    v.system.geometry.bounded hT ht u.high
  have he : ((Model.ball u.n).val^3)⁻¹ * t^3 = (R.val^3)⁻¹ := by
    dsimp only [t]
    rw [div_pow]
    field_simp [R.property.ne',hp.ne']
  rw [map_sub,map_smul,hx _ ht,Real.rpow_ofNat,smul_smul,he] at h
  exact h

end CubicTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end

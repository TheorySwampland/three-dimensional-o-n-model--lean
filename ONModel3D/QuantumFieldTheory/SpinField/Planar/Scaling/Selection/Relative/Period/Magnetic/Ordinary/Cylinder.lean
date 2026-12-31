module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Draw

/-! A finite sensor table realizing a prescribed low energy vector.
The normalization at the ball of the table uses the actual energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference MeasureTheory Meet.Reading Stress Finset
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Stress.Insertion.Radial (Eigen flow UnitRadius band_mono)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Return.Local
open Smooth (Label)
open Response (CubicTest)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {x : space Q Δ} {P : Label s}

local notation "G" => magneticExtension (normalizedKernel Q)

structure Table (v : Model Q Δ m A) (T d : ℝ) (x : space Q Δ) where
  n : ℕ
  f : (↥(box n) → A) → ℝ
  high : (v.cylinder f).read v.system - ((Model.ball n).val^d)⁻¹ • x ∈ (Band.cut Q Δ T)ᗮ

theorem Represents.table (h : Represents P x) (V : Band.Spectrum s T) :
    Nonempty (Table v T P.energy x) := by
  obtain ⟨n,f,hf⟩ := V.inside _ (band_mono (h.low.trans V.cutoff) h.eigen.band)
  let c := ((Model.ball n).val^P.energy)⁻¹
  have he : (v.cylinder (c • f)).vector v.system = c • (v.cylinder f).vector v.system :=
    Subtype.ext (map_smul (Plane.Lift.table v n) c f)
  refine ⟨⟨n,c • f,?_⟩⟩
  rw [Annulus.Local.read,he,map_smul,← smul_sub]
  exact (Band.cut Q Δ T)ᗮ.smul_mem c hf

namespace Table

variable (u : Table v T d x)

def test : CubicTest v T ((Model.ball u.n).val^3 • (((Model.ball u.n).val^d)⁻¹ • x)) where
  n := u.n
  f := u.f
  high := by
    rw [inv_smul_smul₀ (pow_ne_zero 3 (Model.ball u.n).property.ne')]
    exact u.high

theorem coordinate (hx : Eigen G Δ d x) (i : Band.ModeIndex Q Δ T) :
    Band.readings v T u.test.letter i = ⟪x,Band.modeVector v T i⟫ := by
  have h := (Band.cut Q Δ T).inner_left_of_mem_orthogonal
    ((Band.modeFrame v T).basis i).property u.high
  rw [inner_sub_left,real_inner_smul_left,sub_eq_zero] at h
  rw [Band.readings_local v T (x := u.test.letter) (f := u.f) rfl]
  change _ * ⟪(v.cylinder u.f).read v.system,((Band.modeFrame v T).basis i).val⟫ = _
  rw [h]
  by_cases hi : Band.modeDegree v T i = d
  · rw [hi,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos (Model.ball u.n).property d).ne']
  have ho := orthogonal v.system hx ((Band.modeFrame v T).law i) hi
  change _ * (_ * ⟪x,Band.modeVector v T i⟫) = _
  rw [ho,mul_zero,mul_zero]

theorem transport (hx : Eigen G Δ d x) (hT : 0 ≤ T)
    (R : Spacing) (hr : (Model.ball u.n).val ≤ R.val) :
    let t := (Model.ball u.n).val / R.val
    ‖flow G Δ t ((v.cylinder u.f).read v.system) - (R.val^d)⁻¹ • x‖ ≤
      t^T * ‖(v.cylinder u.f).read v.system - ((Model.ball u.n).val^d)⁻¹ • x‖ := by
  intro t
  have hp := (Model.ball u.n).property
  have ht : UnitRadius t := ⟨div_pos hp R.property,(div_le_one R.property).mpr hr⟩
  have h := Multiple.Expansion.orthogonal_decay v.system.geometry.conformal
    v.system.geometry.bounded hT ht u.high
  have he : ((Model.ball u.n).val^d)⁻¹ * t^d = (R.val^d)⁻¹ := by
    dsimp only [t]
    rw [Real.div_rpow hp.le R.property.le,div_eq_mul_inv,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp d).ne']
  rw [map_sub,map_smul,hx _ ht,smul_smul,he] at h
  exact h

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end

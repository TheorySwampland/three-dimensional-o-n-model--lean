module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Omit

/-! As the exterior window grows, ordinary finite conditioning
recovers the signed reading exactly after the Gibbs factor has
been removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}
    {L : Module.Dual ℝ (regular v.fixed)}
open Moment (size size_nonneg)
open Insertion (crop crop_supported)
local notation "X" => regular v.fixed
local notation "V" => table v.estimates L

open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)
variable {r : ℕ} (s : Setup v r) (D : ℕ) (d : Fin r →₀ ℕ)

def curtain (D n : ℕ) := box (4*n) \ box (D/2)

def projection (v : Model Q Δ m A) (D n : ℕ) (x : regular v.fixed) :=
  restrictTo v.fixed (curtain D n) x.val

theorem crop_limit (hc : Letter.Packet.Controlled L)
    (x : X) : Tendsto (fun n => L (crop v.fixed n x)) atTop (𝓝 (L x)) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := hc
  let U := C * size v.fixed (1+k) p x.val
  have ht : Tendsto (fun n : ℕ => U / (n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht)
  rw [dist_comm,dist_eq_norm,← map_sub,le_div_iff₀ (by positivity : 0 < (n+1:ℝ))]
  have hb := crop_bound x n 1 k hp
  rw [stageWeight,pow_one] at hb
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (h _) (by positivity)).trans
    ((mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left hb hC))

theorem recovery (x : X) : Tendsto
    (fun n => term d (law s D) (projection v D n x))
    atTop (𝓝 (term d (law s D) x)) := by
  let L := term d (law s D)
  let F := table v.estimates L
  have hu : Tendsto (fun n => ⟪x.val,(F (box n)).val⟫) atTop (𝓝 (L x)) := by
    refine (crop_limit (v := v) (controlled s D d) x).congr fun n => ?_
    rw [full]
    exact congrArg L (Subtype.ext (restrict_eq _ _).symm)
  have he : Tendsto (fun n => ⟪x.val,(F (box n)).val - (F (box n \ box (D/2))).val⟫)
      atTop (𝓝 0) := by
    have hh := (interior_limit s D d).const_mul ‖x.val‖
    rw [mul_zero] at hh
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_inner_le_norm ..) hh)
  have h := hu.sub he
  simp only [sub_zero,inner_sub_right,sub_sub_cancel,F,full] at h
  exact h.comp (tendsto_atTop_mono (f := id) (g := fun n => 4*n)
    (fun n => by dsimp; omega) tendsto_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end

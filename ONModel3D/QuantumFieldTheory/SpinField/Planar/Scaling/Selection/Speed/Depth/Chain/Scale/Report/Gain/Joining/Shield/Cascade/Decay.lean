module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Power

/-! The radial bound controls the square norm of a prediction in the separating band. Its radius may be chosen anywhere inside the next gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Equator.Rigid (normalizedKernel normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction)
open Letter.Packet.Field.Plane (remote scales)
open Recovery.Layer.Match.Sphere (unit)
open Network.Height
open Network.Flow (radial)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {X Y : Φ → ℝ} {p n : ℕ}
local notation "step" => radial (normalizedKernel Q) Δ 2
local notation "Tags" => Window.readings (remote 0 unit)
open Letter.Packet.Field.Annulus (within band)
open Recovery.Strong.Magnetic (info_mono)

variable {C T δ η M : ℝ} {U F : Φ → ℝ} {h : Local r X} {j : ℕ} {a : Strip T}
    {s : Radial.System Q Δ}

theorem predict_norm (s : Radial.System Q Δ) (h : Local r X)
    (hy : Prediction (normalizedLaw Q) R X Y) (hr : r.val = R.val/2 * ((2:ℝ)⁻¹ ^ n)) :
    lpNorm Y 2 (normalizedLaw Q).toMeasure ≤ ‖(step ^ n) (h.read s)‖ := by
  have ht := Stress.Multiple.Expansion.unit_pow
    (show UnitRadius (2:ℝ)⁻¹ from ⟨by norm_num,by norm_num⟩) n
  let t : Spacing := ⟨_,ht.1⟩
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  let P := h.vector s
  let V := (hy.local.vector s).val
  have ho : V ∈ Radial.exterior s 0 d :=
    Annulus.outer s (U := band 0 R.val) (fun _ hu => hu.1) (hy.local.mem _ 2) hy.annular
  have hd := Radial.crossed s 0 (R := d) (t := t) hr ht.2 P ⟨V,ho⟩
  have hn : ‖V‖^2 ≤ ‖(step ^ n) (h.read s)‖ * ‖V‖ := by
    rw [power_step s]
    refine (hy.inner_self h s).symm.le.trans (hd.le.trans ?_)
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Radial.outward_norm s 0 d ⟨V,ho⟩) (norm_nonneg _))
  have he : lpNorm Y 2 (normalizedLaw Q).toMeasure = ‖V‖ :=
    (Lp.norm_toLp _ (hy.local.mem (normalizedLaw Q) 2)).symm
  rw [he]
  rcases (norm_nonneg V).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (norm_nonneg _)
  rw [sq] at hn
  exact le_of_mul_le_mul_right hn hp

theorem Damping.predict (hd : Damping s p C) (hc : 0 ≤ C)
    (h : Local r X) (hy : Prediction (normalizedLaw Q) R X Y)
    (hr : r.val = R.val/2 * ((2:ℝ)⁻¹ ^ n))
    (hu : lpNorm X 2 (normalizedLaw Q).toMeasure ≤ M)
    (hv : (∫ ω, |X ω| ∂(normalizedLaw Q).toMeasure) ≤ M * Real.sqrt η)
    (hw : C * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) ≤ δ) :
    lpNorm Y 2 (normalizedLaw Q).toMeasure ≤ M * δ := by
  refine (predict_norm s h hy hr).trans ((hd h n).trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add hv
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2:ℝ)⁻¹ ^ p)^n))) hc).trans ?_
  rw [mul_comm _ M,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (lpNorm_nonneg.trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end

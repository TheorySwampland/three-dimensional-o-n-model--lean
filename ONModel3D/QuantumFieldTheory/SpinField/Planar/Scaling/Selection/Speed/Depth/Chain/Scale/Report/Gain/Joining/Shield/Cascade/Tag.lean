module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Removal

/-! Dilating a bounded exterior reading preserves its bound. This controls its pairing with every radial iterate by the absolute first moment inside. -/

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

open Stress.Insertion.Radial (flow_one flow_mul)
open Thermal.Bond.Single (action preserves field)

theorem power_step (s : Radial.System Q Δ) (n : ℕ) (x : space Q Δ) :
    (step ^ n) x = flow (magneticExtension (normalizedKernel Q)) Δ ((2:ℝ)⁻¹ ^ n) x := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,flow_one s.geometry.conformal s.geometry.bounded]
    rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change flow _ _ (2:ℝ)⁻¹ ((step ^ n) x) = _
    have ht : UnitRadius (2:ℝ)⁻¹ := ⟨by norm_num,by norm_num⟩
    rw [ih,flow_mul s.geometry.conformal s.geometry.bounded ht
      (Stress.Multiple.Expansion.unit_pow ht n)]

theorem tag (s : Radial.System Q Δ) (h : Local r X) (Z : Tags) {L : ℝ}
    (hz : ∀ ω, |Z.val ω| ≤ L) (n : ℕ) :
    |⟪Window.outer s Z, (step ^ n) (h.read s)⟫| ≤ L * ∫ ω, |X ω| ∂(normalizedLaw Q).toMeasure := by
  have ht := Stress.Multiple.Expansion.unit_pow
    (show UnitRadius (2:ℝ)⁻¹ from ⟨by norm_num,by norm_num⟩) n
  let t : Spacing := ⟨_,ht.1⟩
  let R : Spacing := ⟨r.val/t.val,div_pos r.property t.property⟩
  have hr : r.val = R.val * t.val := (div_mul_cancel₀ _ t.property.ne').symm
  let V : Radial.exterior s 0 unit := ⟨_,Window.outer_mem s Z⟩
  let U : Radial.exterior s 0 R := ⟨_,Window.dilate_mem s R V.property⟩
  have he := Radial.crossed s 0 hr ht.2 (h.vector s) U
  have hw : Radial.outward s 0 R U = Window.outer s Z := Window.outward_dilate s R V
  have hd := preserves (scales s) R
  have ha : ⇑U.val =ᵐ[(normalizedLaw Q).toMeasure] Z.val ∘ field Δ R :=
    (Lp.coeFn_compMeasurePreserving (Window.ambient Q _ Z) hd).trans
      (hd.quasiMeasurePreserving.ae_eq_comp (Window.ambient_ae Q Z))
  rw [power_step s,real_inner_comm,← hw]
  change |⟪flow (magneticExtension (normalizedKernel Q)) Δ t.val
    (Radial.inward s 0 r (h.vector s)),Radial.outward s 0 R U⟫| ≤ _
  rw [← he,L2.inner_def,← integral_const_mul]
  have hi := (h.mem (normalizedLaw Q) 2).integrable one_le_two
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.abs.const_mul L) ?_)
  filter_upwards [h.represents s,ha] with ω h₁ h₂
  rw [h₁,h₂,Real.inner_apply,abs_mul,mul_comm |X ω|]
  exact mul_le_mul_of_nonneg_right (hz _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end

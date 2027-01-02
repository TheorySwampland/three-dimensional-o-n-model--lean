module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Gap
import Mathlib.Tactic.Ring

/-! Normalize an actual point measurement against its projecting sphere. This preserves the original displacement and includes concentric legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical (Spacing)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open Precision.Forest (value)
open Shield.Raw.Gate (discount discount_value)
open Reference Recovery.Letter
open Real (exp)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H : Field 2 → ℝ}
    {x : Point 2} {r : Spacing} {L M : ℝ}

variable {B : Type} [Fintype B] {V : Reader (B × Tag.Bits)}
    {δ t K s η a b d : ℝ} {ht : 100 ≤ s} {R : Spot → Prop} {A : Field 2 → ℝ}

open Precision.Forest (Bound)
open SiteData (point)

variable {ℓ D : ℝ}
local notation "P₀" => guardedLayout R μ V δ t K ht η a
local notation "ν₀" => discount μ.toMeasure d

theorem Spot.point_bound (w : Spot) (hR : R w) (hw : w.tube ⊆ U)
    (hℓ : 0 < ℓ) (hD : 0 < D) :
    Precision.Forest.Bound P₀ ν₀ U (fun ω => |point μ V δ ℓ D w.x w.r w.color w.y w.R ω|)
      ((D/w.R)^δ / ℓ * exp (K/2)) := by
  have h₀ : Precision.Forest.Bound P₀ ν₀ U (w.leg μ V δ t K) 1 :=
    .residue (.single (.inl ⟨w,hR,hw,rfl⟩))
  have hq := Real.rpow_pos_of_pos (div_pos hD w.start) δ
  have hh := h₀.scale (mul_pos (div_pos hq hℓ) (Real.exp_pos (K/2))).le
  rw [mul_one] at hh
  refine Eq.mp (congrArg (fun X => Precision.Forest.Bound P₀ ν₀ U X ((D/w.R)^δ / ℓ * exp (K/2))) ?_) hh
  funext ω
  rw [Pi.smul_apply,smul_eq_mul,Spot.leg,Spot.read,Spot.size_zero,Pi.smul_apply,smul_eq_mul,
    point,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (div_pos w.start w.r.property) δ),
    abs_of_pos (div_pos (Real.rpow_pos_of_pos (div_pos hD w.r.property) δ) hℓ)]
  have he : exp (K/2) * exp (-K/2) = 1 := by
    rw [← Real.exp_add,neg_div,add_neg_cancel,Real.exp_zero]
  rw [← SiteData.ratio_pow hD w.start w.r.property δ]
  simp only [Spot.origin,ite_true]
  calc
    _ = exp (K/2) * exp (-K/2) *
        ((D/w.R)^δ * (w.R/w.r.val)^δ / ℓ *
          |SiteData.shadow μ (SiteData.motif V δ w.x w.r w.color) w.y w.R ω|) := by ring
    _ = _ := by rw [he,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

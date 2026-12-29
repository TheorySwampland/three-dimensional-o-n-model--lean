module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Successive predictions use the same annulus. Their ordinary
radial readings are exactly a single dilation of the initial one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (flow UnitRadius flow_one flow_mul)

def fraction (m : ℕ) : Spacing :=
  ⟨(width m:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr (width_pos _))⟩

def shrink (R : Spacing) (m : ℕ) : Spacing :=
  ⟨R.val * (fraction m).val,mul_pos R.property (fraction m).property⟩

theorem shrink_eq (R : Spacing) (m : ℕ) :
    R.val = (width m:ℝ) * (shrink R m).val := by
  change R.val = (width m:ℝ) * (R.val * (width m:ℝ)⁻¹)
  rw [mul_left_comm,mul_inv_cancel₀ (Nat.cast_pos.mpr (width_pos m)).ne',mul_one]

variable {μ Q : FieldLaw 2} {m : ℕ} {R : Spacing} {Δ : ℝ} {X : Field 2 → ℝ}
    {Y : ℕ → Field 2 → ℝ}

theorem fraction_small (hm : 2 < (width m:ℝ)) : (fraction m).val < 1/2 := by
  change (width m:ℝ)⁻¹ < 1/2
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hm

theorem fraction_unit (hm : 2 < (width m:ℝ)) : UnitRadius (fraction m).val :=
  ⟨(fraction m).property,(fraction_small hm).le.trans (by norm_num)⟩

theorem shrink_small (R : Spacing) (hm : 2 < (width m:ℝ)) :
    (shrink R m).val ≤ R.val/2 := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (fraction_small hm).le R.property.le

structure Track (μ : FieldLaw 2) (Δ : ℝ) (R : Spacing) (m : ℕ)
    (Y : ℕ → Field 2 → ℝ) : Prop where
  wide : 2 < (width m:ℝ)
  first : Local R (Y 0)
  next : ∀ n, Prediction μ R (Y n ∘ Sensor.D Δ m) (Y (n+1))

theorem Local.track (h : Local R X) (μ : FieldLaw 2) (Δ : ℝ)
    (hm : 2 < (width m:ℝ)) :
    ∃ Y : ℕ → Field 2 → ℝ, Y 0 = X ∧ Track μ Δ R m Y := by
  let T := {f : Field 2 → ℝ // Local R f}
  have he (f : T) : ∃ g : T, Prediction μ R (f.val ∘ Sensor.D Δ m) g.val := by
    obtain ⟨g,hg⟩ := (f.property.scale Δ m (shrink_eq R m)).predict μ (shrink_small R hm)
    exact ⟨⟨g,hg.local⟩,hg⟩
  choose G hG using he
  let y : ℕ → T := fun n => G^[n] ⟨X,h⟩
  refine ⟨fun n => (y n).val,rfl,hm,h,fun n => ?_⟩
  dsimp only [y]
  rw [Function.iterate_succ_apply']
  exact hG _

theorem Track.local (h : Track μ Δ R m Y) (n : ℕ) : Local R (Y n) := by
  cases n with
  | zero => exact h.first
  | succ n => exact (h.next n).local

theorem Track.scaled (h : Track μ Δ R m Y) (n : ℕ) :
    Local (shrink R m) (Y n ∘ Sensor.D Δ m) :=
  (h.local n).scale Δ m (shrink_eq R m)

theorem Track.norm (h : Track μ Δ R m Y) (hμ : ConformalLaw μ Δ) (n p : ℕ) :
    lpNorm (Y n ∘ Sensor.D Δ m) p μ.toMeasure = lpNorm (Y n) p μ.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (h.local n).measurable.aestronglyMeasurable (Sensor.preserving hμ m))

theorem Track.read (h : Track (normalizedLaw Q) Δ R m Y) (s : Radial.System Q Δ)
    (hs : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val)) (n : ℕ) :
    (h.local n).read s = flow (magneticExtension (normalizedKernel Q)) Δ
      ((fraction m).val ^ n) (h.first.read s) := by
  have ht := fraction_unit h.wide
  induction n with
  | zero => rw [pow_zero,flow_one s.geometry.conformal s.geometry.bounded]
  | succ n ih =>
    have hr := (shrink_small R h.wide).trans (half_le_self R.property.le)
    have h₁ := (h.next n).read s hs ((h.scaled n).enlarge hr)
    have h₂ : (h.scaled n).read s = (h.local n).read s :=
      (h.local n).read_scale s m (shrink_eq R m)
    rw [(h.scaled n).nested s (R := R) (t := fraction m) rfl ht.2,h₂,ih,
      flow_mul s.geometry.conformal s.geometry.bounded ht (Multiple.Expansion.unit_pow ht n)] at h₁
    rw [pow_succ']
    exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end

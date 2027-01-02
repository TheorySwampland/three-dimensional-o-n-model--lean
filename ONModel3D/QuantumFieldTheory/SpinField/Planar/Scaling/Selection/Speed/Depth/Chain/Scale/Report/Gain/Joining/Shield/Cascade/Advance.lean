module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Decay

/-! Use an intermediate band of radius twice the last active dilation. The following observation lies completely outside that band. -/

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

theorem Witness.next (hd : Damping s p C) (hc : 0 ≤ C)
    (hsep : ∀ R : Spacing, Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hn : 16 * (2:ℝ)^n ≤ T)
    (hw : C * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) ≤ δ)
    (he : Rare (normalizedLaw Q) a η) (hj : j+1 < a.count)
    (h : Witness (normalizedLaw Q) (a.radius j) (history a.test j) M η) :
    Witness (normalizedLaw Q) (a.radius (j+1)) (history a.test (j+1)) (M * δ) η := by
  obtain ⟨U,hu,h₁,h₂⟩ := h
  let r := a.radius j
  let R : Spacing := ⟨2*(2:ℝ)^n*r.val,mul_pos (by positivity) r.property⟩
  let z := a.radius (j+1)
  have hr : r.val ≤ R.val/2 := by
    change _ ≤ 2*(2:ℝ)^n*r.val/2
    rw [mul_assoc,mul_div_cancel_left₀ _ two_ne_zero]
    exact le_mul_of_one_le_left r.property.le (one_le_pow₀ one_le_two)
  have hr' := hr.trans (half_le_self R.property.le)
  have hz : R.val ≤ z.val/8 := by
    have hi := (mul_le_mul_of_nonneg_right hn r.property.le).trans (a.growth j hj)
    change 2*(2:ℝ)^n*r.val ≤ z.val/8
    linarith only [hi]
  have hz' := hz.trans (div_le_self z.property.le (by norm_num))
  have hf := a.inside hj
  have he' := (a.annular (j+1) hj).mono (info_mono
    (show region z ∩ beyond 0 (z.val/8) ⊆ beyond 0 R.val from
      fun _ hy => hz.trans hy.2)) le_rfl
  obtain ⟨V,hv⟩ := hu.localize.predict (normalizedLaw Q) hr
  have hs := hu.propagate hr' hv (hsep R)
  have hR : r.val = R.val/2 * ((2:ℝ)⁻¹ ^ n) := by
    change r.val = 2*(2:ℝ)^n*r.val/2 * _
    rw [mul_assoc,mul_div_cancel_left₀ _ two_ne_zero,mul_comm ((2:ℝ)^n),inv_pow,
      mul_assoc,mul_inv_cancel₀ (by positivity : (2:ℝ)^n ≠ 0),mul_one]
  have hm := hd.predict hc hu.localize hv hR h₁ h₂ hw
  have hl := hv.local.enlarge hz'
  rw [history_succ]
  exact ⟨_,hs.attach hz' hf he' (a.range _ hj),
    (insert_norm hl hf (a.range _ hj)).trans hm,
    (insert_mean hl hf (a.range _ hj) (he _ hj)).trans
      (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))⟩

theorem Damping.history (hd : Damping s p C) (hc : 0 ≤ C)
    (hsep : ∀ R : Spacing, Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hn : 16 * (2:ℝ)^n ≤ T) (hw : C * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) ≤ δ)
    (he : Rare (normalizedLaw Q) a η) (hj : j < a.count) :
    Witness (normalizedLaw Q) (a.radius j) (history a.test j) (δ^j) η := by
  induction j with
  | zero => rw [pow_zero]; exact Witness.initial he
  | succ j ih =>
    rw [pow_succ]
    exact Witness.next hd hc hsep hn hw he hj (ih (Nat.lt_of_succ_lt hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end

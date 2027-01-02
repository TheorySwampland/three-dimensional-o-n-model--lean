module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The incoming radial norm is paid only once. Inserting one annular test retains this bound and gains the square root of its probability in the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical MeasureTheory Filter
open Equator.Rigid (normalizedLaw normalizedKernel)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (region Local Prediction within beyond band move)
open Recovery.Strong.Magnetic (info info_mono)
open Shield.Cascade
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {s : Radial.System Q Δ}
    {X F : Field 2 → ℝ} {r b R V : Spacing} {p n : ℕ} {K η M δ : ℝ}
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def Divides (P : FieldLaw 2) : Prop :=
  ∀ z : Spacing, Recovery.Separation.Conditional P (within 0 z.val) (beyond 0 z.val) (band 0 z.val)

theorem witness (hsep : Divides μ) (hx : Local r X) (hr : r.val = b.val / 2)
    (hm : ‖hx.read s‖ ≤ M) (hb : b.val ≤ R.val)
    (hf : Local R F) (ho : Measurable[info (beyond 0 b.val)] F)
    (hu : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) (he : (∫ ω, F ω ∂m₀) ≤ η) :
    Witness μ R (F*X) M η := by
  have h₀ : r.val ≤ b.val := hr.le.trans (half_le_self b.property.le)
  obtain ⟨U,hU⟩ := hx.predict μ hr.le
  have hn : lpNorm U 2 m₀ ≤ M := by
    have h := predict_norm s hx hU (n := 0) (by simpa using hr)
    rw [pow_zero] at h
    exact h.trans hm
  have hi : Proxy μ r X X := ⟨hx,hx,fun _ _ _ => rfl⟩
  have hp := (hi.propagate h₀ hU (hsep b)).attach hb hf ho hu
  have hl := hU.local.enlarge hb
  rw [mul_comm F]
  exact ⟨_,hp,(insert_norm hl hf hu).trans hn,(insert_mean hl hf hu he).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))⟩

theorem witness_mirror (hsep : Divides μ) (hd : Damping s p K) (hK : 0 ≤ K)
    (h : Witness μ R X M η) (hR : R.val = V.val/2 * ((2:ℝ)⁻¹ ^ n))
    (hh : R.val ≤ V.val/2) (hw : K * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) ≤ δ) :
    Real.sqrt (∫ ω, X ω * X (Joint.reflect V.val ω) ∂m₀) ≤ δ*M := by
  obtain ⟨U,hu,h₁,h₂⟩ := h
  obtain ⟨Y,hY⟩ := hu.localize.predict μ hh
  have he := hu.propagate (hh.trans (half_le_self V.property.le)) hY (hsep V)
  have hm : Mirror μ V (Joint.reflect V.val) :=
    ⟨Joint.reflected_law s.normalized _,Joint.reflected_twice _,
      fun _ hf => hf.comp (Joint.reflected_info _)⟩
  rw [mul_comm δ]
  exact ((Real.sqrt_le_sqrt (he.reflected hm)).trans_eq (Real.sqrt_sq lpNorm_nonneg)).trans
    (hd.predict hK hu.localize hY hR h₁ h₂ hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end

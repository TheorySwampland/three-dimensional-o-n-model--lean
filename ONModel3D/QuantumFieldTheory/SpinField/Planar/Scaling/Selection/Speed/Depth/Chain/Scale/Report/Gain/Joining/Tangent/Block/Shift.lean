module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Weighted
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! Block estimates for the translates of one magnetic readout.
The weight exponent is fixed and may differ from the dimension
of the law being read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory StatisticalMechanics Filter
open Stress (ConformalLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match.Sphere
open Meet.Restart (shift preserving)

variable {μ : FieldLaw 2} {m : ℕ} {w : Site → ℝ} {Δ ζ C W h : ℝ}

theorem shifted {X : Field 2 → ℝ} (hc : ConformalLaw μ h) (he : Δ + ζ ≤ 1)
    (hC : 0 ≤ C) (hx : Measurable X) (hs : MemLp X 2 μ.toMeasure)
    (hp : ∀ j : Site, |∫ ω, X ω * X (Meet.Restart.shift j ω) ∂μ.toMeasure| ≤ C / (1+‖j‖)^(2*(Δ+ζ)))
    (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) :
    (∫ ω, (∑ i ∈ box m, w i * ((width m:ℝ)^Δ * X (Meet.Restart.shift i ω)))^2 ∂μ.toMeasure) ≤
      26 * W^2 * C / ((width m:ℝ)^ζ)^2 := by
  refine sum he hC (fun i => hs.comp_measurePreserving (preserving hc i)) ?_ hw
  intro i j
  have hi := preserving hc i
  have hshift (ω : Field 2) : Meet.Restart.shift (j-i) (Meet.Restart.shift i ω) = Meet.Restart.shift j ω := by
    change ω.comp ((Reference.translate i).comp (Reference.translate (j-i))) = _
    rw [← Reference.translate_add,add_comm i,sub_add_cancel]
    rfl
  have hpair := hp (j-i)
  have hprod : Measurable (fun ω => X ω * X (Meet.Restart.shift (j-i) ω)) :=
    hx.mul (hx.comp (Meet.Restart.measurable_shift (j-i)))
  conv at hpair =>
    lhs
    arg 1
    rw [← hi.map_eq,integral_map hi.measurable.aemeasurable
      hprod.aestronglyMeasurable]
  simpa only [Function.comp_apply,hshift] using hpair

theorem translated (X : Row) (Δ : ℝ) (i : Site) (ω : Field 2) :
    (X.translate Δ (embed i)).apply ω = X.apply (Meet.Restart.shift i ω) := by
  rw [← Recovery.Letter.Restart.shift_translate]
  exact Recovery.Letter.Restart.shifted_apply X i ω

def Pair (μ : FieldLaw 2) (Δ ζ C : ℝ) (X : Row) : Prop :=
  ∀ j : Site, |Row.pair μ X (X.translate Δ (embed j))| ≤
    C * Row.pair μ X X / (1+‖j‖)^(2*(Δ+ζ))

theorem row {X : Row} (hc : ConformalLaw μ h) (he : Δ + ζ ≤ 1)
    (hC : 0 ≤ C) (hs : X.square μ) (hp : Pair μ Δ ζ C X)
    (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) :
    (∫ ω, (∑ i ∈ box m, w i * ((width m:ℝ)^Δ * (X.translate Δ (embed i)).apply ω))^2
      ∂μ.toMeasure) ≤ 26 * W^2 * (C * Row.pair μ X X) / ((width m:ℝ)^ζ)^2 := by
  have hm := X.continuous_apply.measurable
  simp only [translated]
  exact shifted hc he (mul_nonneg hC (Row.pair_nonneg ..)) hm
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs)
    (fun j => by simpa only [Row.pair,translated] using hp j) hw

theorem small (hz : 0 < ζ) (C W : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, 26 * W^2 * C / ((width m:ℝ)^ζ)^2 ≤ ξ := by
  have h₁ : Tendsto width atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    unfold width
    omega
  have h₂ := (tendsto_rpow_atTop hz).comp (tendsto_natCast_atTop_atTop.comp h₁)
  have h₃ := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h₂
  filter_upwards [h₃.eventually_ge_atTop (26*W^2*C/ξ)] with m hm
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [div_le_iff₀ (by positivity),mul_comm ξ]
  exact (div_le_iff₀ hξ).mp hm

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Cut

/-! Retain the current band event as an exterior multiplier at the next smaller radius. The change of units is charged only on retained readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond)
open Recovery.Strong.Magnetic (info info_le info_mono)
open SiteData (shadow)
open Meet.Marker (word Second)
open scoped Classical

variable {μ : FieldLaw 2} {X Y Z W : Field 2 → ℝ}
    {x y : Point 2} {r R D C δ : ℝ}


variable {a t b : ℝ}

theorem comparison (hs : Markov μ) (hr : 0 < r) (hR : 0 < R)
    (hi : band x r ⊆ within y R) (ho : band y R ⊆ beyond x r)
    (hY : Capped μ.toMeasure Y) (hy : Measurable[info (within x r)] Y)
    (hW : Capped μ.toMeasure W) (hw : Measurable[info (beyond y R)] W)
    (hZ : Capped μ.toMeasure Z) (hz : Measurable[info (band y R)] Z) :
    (∫ ω, W ω * Z ω * ((a*t) • shadow μ Y y R) ω ∂μ.toMeasure) =
      ∫ ω, W ω * Z ω * (a * (t • shadow μ Y x r) ω) ∂μ.toMeasure := by
  simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc a t]
  have he (v u : ℝ) : v * (a*t*u) = (a*t)*(v*u) := mul_left_comm ..
  simp only [he,integral_const_mul]
  exact congrArg ((a*t) * ·) (transfer hs hr hR hi ho hY hy hW hw hZ hz).symm

theorem pay (hs : Markov μ) (hr : 0 < r) (hR : 0 < R)
    (hi : band x r ⊆ within y R) (ho : band y R ⊆ beyond x r)
    (hY : Capped μ.toMeasure Y) (hy : Measurable[info (within x r)] Y)
    (hW : Capped μ.toMeasure W) (hw : Measurable[info (beyond y R)] W)
    (h₀ : 0 ≤ᵐ[μ.toMeasure] W)
    (a t b : ℝ) :
    let X := (a*t) • shadow μ Y y R
    let Z := t • shadow μ Y x r
    (∫ ω, W ω * X ω ^ 2 ∂μ.toMeasure) ≤ b^2 * (∫ ω, W ω ∂μ.toMeasure) +
      a^2 * ∫ ω, W ω * flag b X ω * Z ω ^ 2 ∂μ.toMeasure := by
  intro X Z
  have hX : Capped μ.toMeasure X := (hY.conditional (info_le _)).scale _
  have hx : Measurable[info (band y R)] X :=
    measurable_const.mul stronglyMeasurable_condExp.measurable
  have hZ : Capped μ.toMeasure Z := (hY.conditional (info_le _)).scale _
  apply cut hX hZ hW h₀
  have hv := comparison (a := a) (t := t) hs hr hR hi ho hY hy hW hw
    ((hX.flagged b).mul hX) ((flag_measurable hx b).mul hx)
  simpa only [Pi.mul_apply,mul_assoc] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

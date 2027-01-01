module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair

/-! A bounded observable supported in an inner ball can be projected to either of two nested bands without changing its pairings with exterior and outer-band factors. -/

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


def Markov (μ : FieldLaw 2) : Prop :=
  ∀ (x : Point 2) (R : ℝ), 0 < R →
    Recovery.Separation.Conditional μ (within x R) (beyond x R) (band x R)

theorem transfer (hs : Markov μ) (hr : 0 < r) (hR : 0 < R)
    (hi : band x r ⊆ within y R) (ho : band y R ⊆ beyond x r)
    (hX : Capped μ.toMeasure X) (hx : Measurable[info (within x r)] X)
    (hW : Capped μ.toMeasure W) (hw : Measurable[info (beyond y R)] W)
    (hZ : Capped μ.toMeasure Z) (hz : Measurable[info (band y R)] Z) :
    (∫ ω, W ω * Z ω * shadow μ X x r ω ∂μ.toMeasure) =
      ∫ ω, W ω * Z ω * shadow μ X y R ω ∂μ.toMeasure := by
  have hm := info_le (band y R)
  have ht : Measurable[info (band y R)] (μ.toMeasure[W | info (band y R)] * Z) :=
    stronglyMeasurable_condExp.measurable.mul hz
  have hb := (hW.conditional hm).mul hZ
  have hv := hX.conditional (info_le (band x r))
  have hh : Measurable[info (within y R)] (shadow μ X x r) :=
    stronglyMeasurable_condExp.measurable.mono (info_mono hi) le_rfl
  have he := project_pair hm hv hW hZ hz
    (hs y R hR _ W hh hw hv.mem hW.mem)
  have hp := Letter.Packet.Field.Annulus.pair (hs x r hr) hx
    (ht.mono (info_mono ho) le_rfl) hX.mem hb.mem
  have ha := project hm hW (hZ.mul (hX.conditional hm))
    (hz.mul stronglyMeasurable_condExp.measurable)
  refine he.trans ((project hm hv hb ht).trans ?_)
  have he' : (∫ ω, μ.toMeasure[W | info (band y R)] ω * Z ω * shadow μ X x r ω ∂μ.toMeasure) =
      ∫ ω, μ.toMeasure[W | info (band y R)] ω * Z ω * X ω ∂μ.toMeasure := by
    refine (integral_congr_ae ?_).trans (hp.trans (integral_congr_ae ?_))
    · exact .of_forall fun _ => mul_comm ..
    exact .of_forall fun _ => mul_comm ..
  refine he'.trans ((project hm hX hb ht).symm.trans ?_)
  refine (integral_congr_ae ?_).trans (ha.trans (integral_congr_ae ?_))
  · exact .of_forall fun _ => (mul_assoc ..).trans (mul_comm ..)
  exact .of_forall fun _ => (mul_comm ..).trans (mul_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

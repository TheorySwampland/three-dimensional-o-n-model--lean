module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Density
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Density

/-! For a bounded window the Laplace germ suffices to pass from
scalar powers to arbitrary square-integrable Borel readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory ProbabilityTheory Filter
open Stress.Shear.Net.Law
open scoped Topology

namespace Spherical

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {X : Ω → E} {u : Ω → ℝ}

private theorem finite_germ (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω)
    (hp : MemLp u 2 P) {Y : Ω → ℝ}
    (he : ∀ᶠ t in 𝓝 (0:ℝ), MemLp (fun ω => Real.exp (t * Y ω)) 2 P) :
    0 ∈ interior (integrableExpSet Y (tilt P u)) :=
  mem_interior_iff_mem_nhds.mpr (he.mono fun _ h => tilt_integrable hu hn hp h)

theorem integral_zero [SecondCountableTopology E] [CompleteSpace E]
    [IsFiniteMeasure P] (hu : Measurable u) (hp : MemLp u 2 P)
    (hx : Measurable X) (he : ∀ L : StrongDual ℝ E, ∀ᶠ t in 𝓝 (0:ℝ),
      MemLp (fun ω => Real.exp (t * L (X ω))) 2 P)
    (hm : ∀ (L : StrongDual ℝ E) (n : ℕ), MemLp (fun ω => L (X ω)^n) 2 P)
    (hz : ∀ (L : StrongDual ℝ E) (n : ℕ), (∫ ω, u ω * L (X ω)^n ∂P) = 0)
    {F : E → ℝ} (hF : Measurable F) (hf : MemLp (fun ω => F (X ω)) 2 P) :
    (∫ ω, u ω * F (X ω) ∂P) = 0 := by
  let A := tilt P (fun ω => max (u ω) 0)
  let B := tilt P (fun ω => max (-u ω) 0)
  have : IsFiniteMeasure A := tilt_finite (hu.max measurable_const)
    (fun _ => le_max_right ..) hp.pos_part
  have : IsFiniteMeasure B := tilt_finite (show Measurable (fun ω => max (-u ω) 0) from hu.neg.max measurable_const)
    (fun _ => le_max_right ..) hp.neg_part
  have h : A.map X = B.map X := by
    apply Measure.ext_of_charFunDual
    funext L
    have hY := L.continuous.measurable.comp hx
    rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
      Measure.map_map L.continuous.measurable hx,Measure.map_map L.continuous.measurable hx]
    rw [← complexMGF_mul_I hY.aemeasurable,← complexMGF_mul_I hY.aemeasurable]
    refine complex_eq (finite_germ (hu.max measurable_const) (fun _ => le_max_right ..)
      hp.pos_part (he L)) (finite_germ (hu.neg.max measurable_const) (fun _ => le_max_right ..)
        hp.neg_part (he L)) ?_ 1
    exact fun n => sub_eq_zero.mp ((tilt_diff hu hp (hm L n)).trans (hz L n))
  have hh := congrArg (fun Q => ∫ y, F y ∂Q) h
  change (∫ y, F y ∂A.map X) = ∫ y, F y ∂B.map X at hh
  rw [integral_map hx.aemeasurable hF.aestronglyMeasurable,
    integral_map hx.aemeasurable hF.aestronglyMeasurable] at hh
  exact (tilt_diff hu hp hf).symm.trans (sub_eq_zero.mpr hh)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

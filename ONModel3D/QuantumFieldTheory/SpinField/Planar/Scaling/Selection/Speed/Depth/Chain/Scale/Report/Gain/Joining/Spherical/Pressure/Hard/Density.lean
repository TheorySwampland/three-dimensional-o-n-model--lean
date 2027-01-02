module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Cubic
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar
import Mathlib.Tactic.Positivity

/-! Transfer the factorial estimate to physical coordinates. Each inverse
chord singularity includes the correct translated sphere Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open MeasureTheory Set Metric
open QFTInfra.Foundation (Point)
open Network.Volume (unitVolume unitVolume_pos)
open Atlas (area north north_norm embed embed_norm embed_continuous origin jac)
open scoped ENNReal Topology Classical

variable {n m : ℕ} {r t : ℝ}

open Letter.Period.Magnetic
open QFTInfra.Foundation (Config)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict (pi_withDensity)
open Filter

theorem chord_pos {x y : Point 2} (h : x ≠ y) : 0 < chord x y := by
  refine dist_pos.mpr fun he => h ?_
  have hh : x - origin = y - origin := Atlas.chart_inj north he
  simpa only [sub_add_cancel] using congrArg (· + origin) hh

theorem nearest_pos {x : Config 2 n} (hx : Function.Injective x) (i : Fin n) :
    0 < nearest x i := by
  rcases (linked x i).2 with h|⟨j,hj,he⟩
  · exact zero_lt_one.trans_le h
  exact he.symm ▸ chord_pos (hx.ne (Ne.symm hj))

theorem measurable_nearest (i : Fin n) : Measurable (fun x : Config 2 n => nearest x i) := by
  apply measurable_of_Ioi
  intro r
  have he : (fun x : Config 2 n => nearest x i) ⁻¹' Ioi r =
      {x : Config 2 n | r < (1:ℝ)} ∩ ⋂ j ∈ Finset.univ.erase i, {x | r < chord (x i) (x j)} := by
    ext x
    simp only [mem_preimage,mem_Ioi,nearest,Packing.lt_nearest,mem_inter_iff,mem_iInter,
      Set.mem_ofPred_eq]
  rw [he]
  refine (measurableSet_lt measurable_const measurable_const).inter ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  have h (k : Fin n) : Measurable (fun x : Config 2 n => Atlas.embed (x k)) :=
    embed_continuous.measurable.comp (measurable_pi_apply k)
  exact measurableSet_lt measurable_const ((h i).dist (h j))

theorem measurable_majorant (α : ℝ) : Measurable (majorant (n := n) α) :=
  Finset.measurable_prod _ fun i _ => (measurable_nearest i).pow_const _

theorem majorant_nonneg (α : ℝ) (x : Config 2 n) : 0 ≤ majorant α x :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (nearest_nonneg _ _) _

def weight (x : Config 2 n) := ∏ i, density (x i)
def cover (α : ℝ) (x : Config 2 n) := weight x * majorant α x

theorem weight_pos (x : Config 2 n) : 0 < weight x :=
  Finset.prod_pos fun _ _ => density_pos _

theorem measurable_weight : Measurable (weight (n := n)) :=
  Finset.measurable_prod _ fun i _ =>
    (jacobian_measurable.comp (measurable_pi_apply i)).const_mul _

theorem measurable_cover (α : ℝ) : Measurable (cover (n := n) α) :=
  measurable_weight.mul (measurable_majorant α)

theorem cover_nonneg (α : ℝ) (x : Config 2 n) : 0 ≤ cover α x :=
  mul_nonneg (weight_pos _).le (majorant_nonneg ..)

theorem product_law (n : ℕ) :
    Measure.pi (fun _ : Fin n => law) =
      volume.withDensity (fun x : Config 2 n => ENNReal.ofReal (weight x)) := by
  have he (x : Config 2 n) : ENNReal.ofReal (weight x) = ∏ i, ENNReal.ofReal (density (x i)) :=
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (density_pos _).le
  simp_rw [he]
  let : SigmaFinite (volume.withDensity fun x => ENNReal.ofReal (density x)) :=
    inferInstanceAs (SigmaFinite law)
  exact pi_withDensity (V := Fin n) (X := fun _ => Point 2) (μ := fun _ => volume)
    (f := fun _ x => ENNReal.ofReal (density x)) fun _ => density_measurable

theorem integral_bound {α : ℝ} (hα : 0 ≤ α) (hu : 2*α < 3) (n : ℕ) :
    Integrable (cover (n := n) α) ∧
      (∫ x : Config 2 n, cover α x) ≤ Packing.rate packingCost α ^ n *
        (n.factorial:ℝ)^(α/3) := by
  have h := packing hα hu n
  rw [product_law,lintegral_withDensity_eq_lintegral_mul _
    measurable_weight.ennreal_ofReal (measurable_majorant α).ennreal_ofReal] at h
  have bound : (∫⁻ x : Config 2 n, ENNReal.ofReal (cover α x)) ≤
      ENNReal.ofReal (Packing.rate packingCost α ^ n * (n.factorial:ℝ)^(α/3)) :=
    le_trans (le_of_eq <| lintegral_congr fun x => ENNReal.ofReal_mul (weight_pos x).le) h
  have hi : Integrable (cover (n := n) α) := by
    refine ⟨(measurable_cover α).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (cover_nonneg α _)]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (cover_nonneg α))] at bound
  have hp := Packing.rate_pos packingCost_nonneg hu
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end

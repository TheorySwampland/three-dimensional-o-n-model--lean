module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! The two moving legs occur once on each copy. Dividing the test by
their squared cylindrical weight leaves the original plane integral
times the common positive factor of the incoming sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial (Good)
open Stress.Insertion.Radial.Buffer (mass)
open Dose.Neutral.Dipole (vacuum)
open Dose.Neutral.Fourier (cosine)
open Uniqueness.Rank.Radial Angular
open Angular.Initial (Region)
open Angular.Double (wedge)
open scoped Topology InnerProductSpace

variable {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {n : ℕ} {a : Sheet}
    {R : Region a} {κ : Location → ℝ}

open Angular.Lattice (Zone)
open Angular.Response (point entry cylinder)

def plane (Δ : ℝ) (κ : Location → ℝ) (p : Location) :=
  κ p * ((weight Δ (two p))^2)⁻¹

theorem plane_support (Δ : ℝ) (κ : Location → ℝ) : tsupport (plane Δ κ) ⊆ tsupport κ :=
  tsupport_mul_subset_left

theorem weight_pos (Δ : ℝ) {z : Config 2 n} (hz : Good z) : 0 < weight Δ z :=
  Finset.prod_pos fun i _ => Stress.Insertion.Radial.Buffer.mass_pos Δ (hz.2.1 i)

theorem weight_continuous (Δ : ℝ) {z : Config 2 n} (hz : Good z) :
    ContinuousAt (weight Δ) z :=
  tendsto_finsetProd Finset.univ fun i _ => Angular.mass_limit tendsto_id hz Δ i

theorem plane_continuous (Δ : ℝ) (hκ : Continuous κ) (hs : tsupport κ ⊆ R.site) :
    Continuous (plane Δ κ) := by
  refine continuous_of_tsupport fun p hp => ?_
  have hg := Initial.head_good (R.pair (hs (plane_support Δ κ hp)))
  have hc := (weight_continuous Δ hg).comp (continuous_two.continuousAt (x := p))
  exact hκ.continuousAt.mul ((hc.pow 2).inv₀ (pow_ne_zero 2 (weight_pos Δ hg).ne'))

theorem plane_cancel (Δ : ℝ) (κ : Location → ℝ) {p : Location} (hp : Good (two p)) :
    plane Δ κ p * (weight Δ (two p))^2 = κ p := by
  rw [plane,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (weight_pos Δ hp).ne'),mul_one]

theorem twin_cancel (Δ : ℝ) (κ : Location → ℝ) {u : Location × Location}
    (hu : u ∈ R.clear) :
    (plane Δ κ u.1 * plane Δ κ u.2) * (weight Δ (four u))^2 = κ u.1 * κ u.2 := by
  have he : weight Δ (four u) = weight Δ (two u.1) * weight Δ (two u.2) := by
    rw [weight,weight,weight,Fin.prod_univ_four,Fin.prod_univ_two,Fin.prod_univ_two,
      mul_assoc _ _ (mass Δ _)]
    rfl
  rw [he,mul_pow,mul_mul_mul_comm,plane_cancel Δ κ (Initial.head_good (R.pair hu.1.1)),
    plane_cancel Δ κ (Initial.head_good (R.pair hu.1.2))]

private theorem weighted_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Copies K Δ) {f : X → Copies K Δ} {w : X → ℝ}
    (hi : Integrable (fun y => w y • f y) μ) :
    ⟪v,∫ y, w y • f y ∂μ⟫_ℝ = ∫ y, w y * ⟪v,f y⟫_ℝ ∂μ := by
  simpa only [innerSL_apply_apply,real_inner_smul_right] using
    ((innerSL ℝ v).integral_comp_comm hi).symm

theorem cylinder_eq (p : Angular.Profile K Δ) (hu : Δ ≤ 3/4) (x : Dose.Leg.Magnetic K Δ)
    (R : Region a) (hne : R.site.Nonempty) (hκ : Continuous κ) (t : ℝ) :
    cylinder (Zone.ofRegion R) (κ := plane Δ κ) x a.q t a.z =
      weight Δ a.z * ⟪wedge (vacuum K Δ) x,Initial.start K Δ R κ t⟫_ℝ := by
  let X := wedge (vacuum K Δ) x
  let w := weight Δ a.z
  have h₀ : ⟪X,wedge (vacuum K Δ) (point K Δ a.q a.z)⟫_ℝ =
      w * ⟪X,Initial.basic K Δ a⟫_ℝ := by
    change ⟪X,wedge (vacuum K Δ) (w • cosine K Δ a.z a.q)⟫_ℝ = _
    rw [← Double.bundle_apply,map_smul,real_inner_smul_right,Double.bundle_apply]
    rfl
  have h₁ : (∫ u in R.site, plane Δ κ u * entry x ![true,false] ![true,false] a.q
      (two u) a.z) = w * ⟪X,Initial.first K Δ R κ⟫_ℝ := by
    rw [Initial.first,weighted_inner X (Initial.first_integrable p.geometry R hκ),
      ← integral_const_mul]
    refine setIntegral_congr_fun R.site_compact.measurableSet fun u hu' => ?_
    rw [linear_entry,← mul_assoc,← mul_assoc,plane_cancel Δ κ (Initial.head_good (R.pair hu'))]
    rw [mul_comm _ (weight Δ a.z),mul_assoc]
    rfl
  have h₂ (b : Bool) : (∫ u in R.clear, (plane Δ κ u.1 * plane Δ κ u.2) *
      entry x (signs4 b) (signs4 (!b)) a.q (four u) a.z) =
      w * ⟪X,Initial.second K Δ R κ⟫_ℝ := by
    rw [Initial.second,weighted_inner X (Initial.second_integrable p hu R hne hκ),
      ← integral_const_mul]
    refine setIntegral_congr_fun R.clear_measurable fun u hu' => ?_
    rw [quadratic_entry,← mul_assoc,← mul_assoc,twin_cancel Δ κ hu']
    rw [mul_comm _ (weight Δ a.z),mul_assoc]
    rfl
  rw [Initial.start,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  unfold Response.cylinder
  change ⟪X,_⟫_ℝ + (2*t) * (∫ u in R.site, _) + (t^2 * (1/2:ℝ)) *
    ((∫ u in R.clear, _) + ∫ u in R.clear, _) = _
  erw [h₀,h₁,h₂ true,h₂ false]
  unfold X w
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Seed
end

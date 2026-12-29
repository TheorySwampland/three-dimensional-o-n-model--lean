module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A translated magnetic probe, read at the radius of the
block and multiplied by its physical normalization, becomes a
nonnegative window of mass one in the unit coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Critical.Interaction (radius)
open Model (ball)
open scoped Topology Classical RealInnerProductSpace

variable {n : ℕ} {x : Config 2 n} {ψ : RealTest} {μ : FieldLaw 2} {ε : ℝ}

open Stress.Shear.Net.Window (unitTest unit_apply)
open Annulus.Symmetry.Physical.Translation (test)

def density (Δ : ℝ) (ψ : RealTest) (N : ℕ) (i : Site) : RealTest :=
  ((ball N).val^Δ / (∫ x, ψ x)) • unitTest Δ (ball N) 0 (test (embed i) ψ)

theorem density_apply (Δ : ℝ) (ψ : RealTest) (N : ℕ) (i : Site) (y : Point 2) :
    density Δ ψ N i y = (ball N).val ^ 3 / (∫ x, ψ x) * ψ ((ball N).val • y - embed i) := by
  have hr : 0 < (ball N).val := (ball N).property
  rw [density,smul_apply,unit_apply,smul_eq_mul,add_zero]
  change _ * (_ * ψ ((ball N).val • y - embed i)) = _
  rw [Real.rpow_sub hr,Real.rpow_ofNat]
  have h := Real.rpow_pos_of_pos hr Δ
  field_simp

variable (hp : Pack.Probe μ ψ)
include hp

theorem integral_pos : 0 < ∫ y, ψ y :=
  integral_pos_of_integrable_nonneg_ne_zero ψ.continuous ψ.integrable hp.nonneg hp.positive.ne'

theorem nonneg (Δ : ℝ) (N : ℕ) (i : Site) (y : Point 2) : 0 ≤ density Δ ψ N i y := by
  rw [density_apply]
  exact mul_nonneg (div_nonneg (pow_nonneg (ball N).property.le _) (integral_pos hp).le)
    (hp.nonneg _)

theorem mass (Δ : ℝ) (N : ℕ) (i : Site) : (∫ y, density Δ ψ N i y) = 1 := by
  have hr : 0 < (ball N).val := (ball N).property
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp_rw [density_apply]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun y => ψ (y-embed i)) (ball N).val (hR := hr.le),hd,smul_eq_mul,
    integral_sub_right_eq_self]
  have ht := integral_pos hp
  field_simp

theorem support (Δ : ℝ) (N : ℕ) (i : Site) {y : Point 2}
    (hy : y ∈ tsupport ⇑(density Δ ψ N i)) : dist y (center N i) ≤ (ball N).val⁻¹/4 := by
  refine Metric.mem_closedBall.mp ((closure_minimal ?_ Metric.isClosed_closedBall) hy)
  intro x hx
  have hn : ‖(ball N).val • x - embed i‖ < 1/4 := by
    by_contra! h
    exact hx (by rw [density_apply,hp.margin _ h,mul_zero])
  have hr : 0 < (ball N).val := (ball N).property
  rw [Metric.mem_closedBall,dist_eq_norm,center]
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← smul_inv_smul₀ hr.ne' (embed i)] at hn
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hr.le] at hn
  rw [← mul_div_assoc,mul_inv_cancel₀ hr.ne']
  exact hn.le

theorem compact (Δ : ℝ) (N : ℕ) (i : Site) : HasCompactSupport ⇑(density Δ ψ N i) :=
  (isCompact_closedBall (center N i) ((ball N).val⁻¹/4)).of_isClosed_subset
    (isClosed_tsupport _) (fun _ hy => support hp Δ N i hy)

theorem near (Δ : ℝ) (x : Config 2 n) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j, ∀ y ∈ tsupport ⇑(density Δ ψ N (grid N (x j))),
      dist y (x j) ≤ ε := by
  filter_upwards [fine.eventually_le_const (half_pos he)] with N hN j y hy
  refine (dist_triangle _ (center N (grid N (x j))) _).trans ?_
  exact (add_le_add (support hp Δ N _ hy) (distance N (x j))).trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end

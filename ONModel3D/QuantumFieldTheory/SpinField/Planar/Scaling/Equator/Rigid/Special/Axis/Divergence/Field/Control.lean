module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Monotone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Major
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Hankel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The signals of the report network at a cluster law are controlled
uniformly in their width. The unit of the network is the susceptibility
of a ball of that width, and the two-point function decreases. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Collision (State moment Window)
open Pair.Physical (mass_limit localWindow)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open Stress StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))

include hν hS hp hn hl

private theorem bulk (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun x : Point 2 => 2 * line Q (Interaction.radius x)) (Metric.closedBall 0 (2*ε)) := by
  by_contra h
  exact (mass_limit hν hS hp hn hl hε).1.ne' (integral_undef h)

omit hn hl in
private theorem line_nonneg (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} (hx : x ≠ 0) :
    0 ≤ line Q (Interaction.radius x) :=
  (Rigid.line_order hν hS hp hQ (Collision.radius_pos hx) le_rfl).1

/-- Doubling of the susceptibility. -/
theorem mass_double (hQ : Q ∈ clusterLaws ν S p) {ε : ℝ} (hε : 0 < ε) : Pair.Physical.mass Q (2*ε) ≤ 8 * Pair.Physical.mass Q ε := by
  let f (x : Point 2) := 2 * line Q (Interaction.radius x)
  have hs : Pair.Physical.mass Q (2*ε) = 8 * ∫ x in Metric.closedBall (0 : Point 2) (2*ε), f ((2:ℝ) • x) := by
    have h := Measure.setIntegral_comp_smul (volume : Measure (Point 2)) f
      (Metric.closedBall (0 : Point 2) (2*ε)) (two_ne_zero (α := ℝ))
    rw [smul_closedBall _ _ (by positivity),smul_zero,Real.norm_two] at h
    rw [h,Module.finrank_fin_fun,abs_of_pos (by norm_num),smul_eq_mul,← mul_assoc]
    norm_num
    rfl
  rw [hs]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb := bulk hν hS hp hn hl ε hε
  have hne : ∀ᵐ x : Point 2 ∂volume.restrict (Metric.closedBall 0 (2*ε)), x ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  refine integral_mono_of_nonneg ?_ hb ?_
  · filter_upwards [hne] with x hx
    exact mul_nonneg two_pos.le (line_nonneg hν hS hp hQ (smul_ne_zero two_ne_zero hx))
  · filter_upwards [hne] with x hx
    have hr : Interaction.radius ((2:ℝ) • x) = 2 * Interaction.radius x :=
       Stress.Geometry.radius_smul two_pos.le x
    change 2 * line Q (Interaction.radius ((2:ℝ) • x)) ≤ 2 * line Q (Interaction.radius x)
    rw [hr]
    have hp' := Collision.radius_pos hx
    exact mul_le_mul_of_nonneg_left (Rigid.line_order hν hS hp hQ hp' (by linarith only [hp'])).2 two_pos.le

/-- The variance of a window of height A on a ball of radius r. -/
theorem variance_window (hQ : Q ∈ clusterLaws ν S p) {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) {q : RealTest}
    (z : Point 2) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ A) (hs : ∀ y, q y ≠ 0 → ‖y - z‖ ≤ r) :
    Collision.pair Q q q ≤ A^2 * (2*r)^3 * Pair.Physical.mass Q r := by
  let h (x : Point 2) := (Metric.closedBall (0 : Point 2) (2*r)).indicator
    (fun x => 2 * line Q (Interaction.radius x)) x
  let e (x : Point 2) := (Metric.closedBall z r).indicator (fun _ => A^2) x
  have hh : Integrable h := (integrable_indicator_iff measurableSet_closedBall).mpr (bulk hν hS hp hn hl r hr)
  have he : Integrable e := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (measure_closedBall_lt_top.ne))
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hi,hread⟩ := hg.represents hν hS hp hQ q q
  have hm : Integrable (fun u : Point 2 × Point 2 => e u.2 * h (u.1-u.2)) (volume.prod volume) :=
    Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) he hh
  have hv : (∫ x, e x) = A^2 * (2*r)^3 := by
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,measureReal_def,
      Real.volume_pi_closedBall _ hr.le,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm,
      Fintype.card_fin]
  have hh₀ : (∫ x, h x) = Pair.Physical.mass Q r := integral_indicator measurableSet_closedBall
  have hc : (∫ u : Point 2 × Point 2, e u.2 * h (u.1-u.2)) = A^2 * (2*r)^3 * Pair.Physical.mass Q r := by
    rw [Measure.volume_eq_prod,integral_prod_symm _ hm]
    have hin (y : Point 2) : (∫ x : Point 2, e y * h (x-y)) = e y * Pair.Physical.mass Q r := by
      rw [integral_const_mul,integral_sub_right_eq_self h y,hh₀]
    simp only [hin]
    rw [integral_mul_const,hv]
  have hne : ∀ᵐ u : Point 2 × Point 2, u.1 ≠ u.2 := by
    have he' := (measurePreserving_prod_sub_swap (volume : Measure (Point 2)) volume).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Point 2)))
    exact he'.mono fun _ hu => sub_ne_zero.mp hu
  rw [hread,← hc]
  refine integral_mono_ae hi hm ?_
  filter_upwards [hne] with u hu
  have hk : 2 * Magnetic.kernel Q 2 ![0,0] ![u.1,u.2] = 2 * line Q (Interaction.radius (u.1-u.2)) :=
    congrArg (2 * ·) (Rigid.radial hν hS hp hQ hu)
  have hl₀ := line_nonneg hν hS hp hQ (sub_ne_zero.mpr hu)
  have he₀ : 0 ≤ e u.2 := Set.indicator_nonneg (fun _ _ => sq_nonneg A) _
  have hh₁ : 0 ≤ h (u.1-u.2) := by
    unfold h
    by_cases hb : u.1-u.2 ∈ Metric.closedBall (0 : Point 2) (2*r)
    · rw [Set.indicator_of_mem hb]; positivity
    · rw [Set.indicator_of_notMem hb]
  change (2 * Magnetic.kernel Q 2 ![0,0] ![u.1,u.2]) * q u.1 * q u.2 ≤ e u.2 * h (u.1-u.2)
  by_cases h₁ : q u.1 = 0
  · rw [h₁,mul_zero,zero_mul]; exact mul_nonneg he₀ hh₁
  by_cases h₂ : q u.2 = 0
  · rw [h₂,mul_zero]; exact mul_nonneg he₀ hh₁
  have hb : u.1-u.2 ∈ Metric.closedBall (0 : Point 2) (2*r) := by
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le_norm_sub_add_norm_sub u.1 z u.2
    rw [norm_sub_rev z] at this
    linarith only [this,hs _ h₁,hs _ h₂]
  have hb₂ : u.2 ∈ Metric.closedBall z r := by rw [Metric.mem_closedBall,dist_eq_norm]; exact hs _ h₂
  rw [show h (u.1-u.2) = 2 * line Q (Interaction.radius (u.1-u.2)) from Set.indicator_of_mem hb _,
    show e u.2 = A^2 from Set.indicator_of_mem hb₂ _,hk,mul_assoc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq]
  exact mul_le_mul (hq _).2 (hq _).2 (hq _).1 hA

omit hν hS hp hn hl in
/-- The common bound of the signal variances. -/
@[expose] def cap (W : Grid.Window) (k : ℕ) : ℝ := 8192 * W.price k ^ 2

private def cover (W : Grid.Window) (k : ℕ) (c : ℝ) (ε : Spacing) (z : Point 2) : RealTest :=
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 ε.val ε.property.ne')
  c • SchwartzMap.compSubConstCLM ℝ z (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm (Sensor.majorant W k))

omit hν hS hp hn hl in
private theorem cover_apply (W : Grid.Window) (k : ℕ) (c : ℝ) (ε : Spacing) (z y : Point 2) :
    cover W k c ε z y = c * (W.price k * Sensor.plateau (ε.val⁻¹ • (y-z))) := rfl

/-- Every signal of the network at a cluster law is controlled, with
constants independent of the width and of the place. -/
theorem control (hQ : Q ∈ clusterLaws ν S p) (W : Grid.Window) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (g : SpinGroup 3) {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) (b : Option Posterior.Axis) (i : Fin 2)
    (ε : Spacing) (z : Point 2) :
    Posterior.Controlled Q (Signal.rate (cap W k)) (max 2 (cap W k))
      (fun ω => ω (componentTest i (Sensor.sample (localWindow W Q ε.val) k hk g u b 3 ε z))) := by
  have hε : 0 < ε.val := ε.property
  let m := Pair.Physical.mass Q ε.val
  have hm : 0 < m := (mass_limit hν hS hp hn hl hε).1
  let c := (√(ε.val^3 * m))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : c^2 * (ε.val^3 * m) = 1 := by
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  let q := cover W k c ε z
  have hP : 0 < W.price k := W.price_pos hk
  have hq₀ (y : Point 2) : 0 ≤ q y := by
    rw [cover_apply]
    exact mul_nonneg hc.le (mul_nonneg hP.le Sensor.plateau.nonneg)
  have hq₁ (y : Point 2) : q y ≤ c * W.price k := by
    rw [cover_apply]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP.le Sensor.plateau.le_one) hc.le
  have hq₂ (y : Point 2) (hy : q y ≠ 0) : ‖y-z‖ ≤ 2*ε.val := by
    rw [cover_apply] at hy
    have h₁ : ε.val⁻¹ • (y-z) ∈ Function.support Sensor.plateau := right_ne_zero_of_mul (right_ne_zero_of_mul hy)
    rw [Sensor.plateau.support_eq,mem_ball_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hε.le,
      inv_mul_lt_iff₀ hε] at h₁
    exact h₁.le.trans_eq (mul_comm _ _)
  have hcompact : HasCompactSupport ⇑q := by
    refine (isCompact_closedBall z (2*ε.val)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall)
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hq₂ y hy
  have hbound (y : Point 2) : |Sensor.sample (localWindow W Q ε.val) k hk g u b 3 ε z y| ≤ q y := by
    have h₁ : Sensor.sample (localWindow W Q ε.val) k hk g u b 3 ε z y =
        c * Sensor.unit W k hk g u b (ε.val⁻¹ • (y-z)) := by
      rw [Sensor.sample_apply,sub_self,Real.rpow_zero,one_mul,Sensor.raw,localWindow,Limit.profile]
      change _ = c * (√u * √((k:ℝ)^3) * W.profile k b g ((k:ℝ) • (ε.val⁻¹ • (y-z))))
      ring
    rw [h₁,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (Sensor.unit_bound W k hk g u b hu _) hc.le
  have hr := FirstZero.cluster_regular hν hS hp hQ
  have hvar : variance Q q ≤ cap W k := by
    have h₁ : (moment Q [q+q] [q+q]).re = Collision.pair Q (q+q) (q+q) := by
      rw [Collision.moment_singleton,Collision.magnetic_pair_of_orthogonal
        (Rigid.cluster_orthogonal hν hS hQ) hr.products,Complex.ofReal_re]
    have h₂ := variance_window hν hS hp hn hl hQ (A := 2*(c*W.price k)) (r := 2*ε.val) (q := q+q)
      (by positivity) (by positivity) z (fun y => ⟨add_nonneg (hq₀ y) (hq₀ y),by
        change q y + q y ≤ _
        linarith only [hq₁ y]⟩) (fun y hy => hq₂ y fun h => hy (by
        change q y + q y = 0
        rw [h,add_zero]))
    have h₃ := mass_double hν hS hp hn hl hQ hε
    rw [variance,h₁]
    calc
      _ ≤ 4 * ((2*(c*W.price k))^2 * (2*(2*ε.val))^3 * (8*m)) :=
        mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by norm_num)
      _ = 8192 * W.price k^2 * (c^2 * (ε.val^3 * m)) := by ring
      _ = _ := by rw [hc₂,mul_one,cap]
  have hvar₀ : 0 ≤ variance Q q := by
    have h := pair_nonneg hr (p := q+q) (q := q+q)
      ⟨hcompact.add hcompact,fun y => add_nonneg (hq₀ y) (hq₀ y)⟩
      ⟨hcompact.add hcompact,fun y => add_nonneg (hq₀ y) (hq₀ y)⟩
    rw [variance]
    positivity
  have hs : HasCompactSupport ⇑(Sensor.sample (localWindow W Q ε.val) k hk g u b 3 ε z) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (Sensor.sample_support _ _ _ _ _ _ _ _ _)
  refine (controlled_of_envelope hr hs ⟨hcompact,hq₀⟩ hbound i).weaken (Signal.rate_pos _).le ?_
    (max_le_max le_rfl hvar)
  have hcap : 0 ≤ cap W k := hvar₀.trans hvar
  unfold Signal.rate
  rw [abs_of_nonneg hcap,abs_of_nonneg hvar₀]
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end

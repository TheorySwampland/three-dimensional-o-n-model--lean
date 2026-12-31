module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Decay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic pointwise error on the annulus contributes no
linear term to the translated special charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)
open Source.Flux.Pole (region)
open Radial.Cylinder (Flat integrable_density charge_sub)
open Radial.Forecast.Experiment (enlarge_bound)
open scoped Topology ContDiff

variable {T U S : Point 2 → Tensor} {V : Point 2 → Point 2} {D h : ℝ} {a : Point 2}

local notation "K" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

theorem collar_bound (hd : 0 < D) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ x ∈ Source.Flux.Pole.region D D, ∀ i j, |T x i j| ≤ B) :
    ‖charge T K (enlarge D)‖ ≤ D^4 * (B * ∫ y, majorant 1 y) := by
  classical
  let F (x : Point 2) : Tensor := if x ∈ Source.Flux.Pole.region D D then T x else 0
  have he : charge T K (enlarge D) = charge F K (enlarge D) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport (fderiv ℝ (enlarge D))
    · simp only [density,F,ite_eq_left (slope hd hx)]
    simp [density,image_eq_zero_of_notMem_tsupport hx]
  rw [he]
  refine charge_bound hd 1 B fun x _ i j => ?_
  unfold F
  split
  · exact ht x ‹_› i j
  simpa using hb

theorem remainder (hd : 0 < D) (ht : Balanced T D) (hu : Balanced U D) (hs : Balanced S D)
    (ha : ‖a‖ < D/4) (h : ℝ) :
    charge (fun x => T (x-a) - U x - h • S x) K (enlarge D) =
      charge (fun x => T (x-a)) K (enlarge D) - charge U K (enlarge D) -
        h * charge S K (enlarge D) := by
  have hk := (velocity_smooth 1).continuous
  have hi : Integrable (density (fun x => T (x-a)) K (enlarge D)) :=
    integrable_density hk (enlarge_smooth _) (enlarge_compact hd) fun x hx =>
      (ht.continuous _ (shift_band ha (slope hd hx))).comp (f := fun y : Point 2 => y-a) (continuousAt_id.sub continuousAt_const)
  have hj := hu.integrable hd hk
  have hl := hs.integrable hd hk
  have hh : Integrable (fun x => density (fun x => T (x-a)) K (enlarge D) x -
      density U K (enlarge D) x) := hi.sub hj
  have he : density (fun x => T (x-a) - U x - h • S x) K (enlarge D) =
      fun x => density (fun x => T (x-a)) K (enlarge D) x -
        density U K (enlarge D) x - h * density S K (enlarge D) x := by
    funext x
    simp only [density,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold charge
  rw [he,integral_sub hh (hl.const_mul _),integral_sub hi hj,integral_const_mul]

theorem vanish (hd : 0 < D) (ht : Balanced T D) (i : Fin 3) (hi : i ≠ 2)
    (hk : charge T K (enlarge D) = 0) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ U S : Point 2 → Tensor, Balanced U D ∧ Balanced S D ∧
      charge U K (enlarge D) = 0 ∧ charge S K (enlarge D) = 0 ∧
      ∀ x ∈ Source.Flux.Pole.region D D, ∀ j k, |T (x-h • QFTInfra.CFT.axis i) j k - U x j k - h*S x j k| ≤ C*h^2) :
    charge T (Probe.angular 2 i) (enlarge D) = 0 := by
  let A := charge T (Probe.angular 2 i) (enlarge D)
  let B := charge T (fun _ => -(QFTInfra.CFT.axis 2 : Point 2)) (enlarge D)
  let M := D^4 * (C * ∫ y, majorant 1 y)
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun h => ‖2*A+h*B‖) (𝓝[>] (0:ℝ)) (𝓝 ‖2*A‖) := by
    simpa using ((tendsto_const_nhds (x := 2*A)).add (h₀.mul_const B)).norm
  have hr : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h₀.const_mul M
  suffices h : ‖2*A‖ ≤ 0 by
    exact (mul_eq_zero.mp (norm_le_zero_iff.mp h)).resolve_left two_ne_zero
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [he,Ioo_mem_nhdsGT (by positivity : 0 < D/4)] with h he hh
  obtain ⟨U,S,hu,hs,h₁,h₂,he⟩ := he
  have hh' := hh.1
  have ha : ‖(h • QFTInfra.CFT.axis i : Point 2)‖ < D/4 := by
    rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,Real.norm_of_nonneg hh'.le,norm_one,mul_one]
    exact hh.2
  have hb := collar_bound (T := fun x => T (x-h • QFTInfra.CFT.axis i) - U x - h • S x) hd
    (mul_nonneg hc (sq_nonneg h)) he
  rw [remainder hd ht hu hs ha,jet ht hd i hi ha,h₁,h₂,hk,mul_zero,sub_zero,sub_zero,zero_add] at hb
  apply le_of_mul_le_mul_left _ hh'
  change h * ‖2*A+h*B‖ ≤ h * (M*h)
  rw [← show ‖h * (2*A+h*B)‖ = h * ‖2*A+h*B‖ by
    rw [norm_mul,Real.norm_of_nonneg hh'.le],show h*(2*A+h*B) = 2*h*A + h^2*B by ring]
  exact hb.trans_eq (by unfold M; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end

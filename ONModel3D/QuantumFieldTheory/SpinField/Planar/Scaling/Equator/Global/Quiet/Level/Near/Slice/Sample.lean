module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the spherical moment formulas to a rotation invariant
functional by radial sampling. Neither formula assumes a continuous
density for the unsmoothed first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Mean (Functional profile)
open scoped Topology

variable {φ : Functional} {ε C s : ℝ} {g : ℝ → ℝ}

def Invariant (φ : Functional) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ x y, radius x = radius y → profile φ ε x = profile φ ε y

def along (φ : Functional) (ε r : ℝ) := profile φ ε (event.symm (r,0))

theorem along_continuous (φ : Functional) (hε : 0 < ε) : Continuous (along φ ε) :=
  (Mean.profile_continuous φ hε).comp (event.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem Invariant.along_eq (h : Invariant φ) (hε : 0 < ε) (x : Point 2) :
    along φ ε (radius x) = profile φ ε x := by
  apply h ε hε
  rw [event_radius,norm_zero,zero_pow (by decide),add_zero]
  exact sqrt_sq (sqrt_nonneg _)

def angular (g : ℝ → ℝ) :=
  future.indicator (fun x : Point 2 => x 0 * (g (radius x)/radius x))

theorem time_le (x : Point 2) : |x 0| ≤ radius x := by
  refine le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (0:Fin 3))

theorem angular_integrable (hg : Measurable g) (hi : Integrable (fun x : Point 2 => g (radius x))) :
    Integrable (angular g) := by
  have hm := Stress.Geometry.continuous_radius.measurable
  refine Integrable.indicator (hi.norm.mono'
    (((measurable_pi_apply 0).mul ((hg.comp hm).div hm)).aestronglyMeasurable)
    (.of_forall fun x => ?_)) (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have h₀ : 0 ≤ radius x := sqrt_nonneg _
  rw [norm_mul,Real.norm_eq_abs (x 0),norm_div,Real.norm_of_nonneg h₀]
  rcases h₀.eq_or_lt with he|hp
  · rw [← he,div_zero,mul_zero]
    exact norm_nonneg _
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_left (time_le x) (norm_nonneg _)

theorem average_eval (h : Invariant φ) (hg : Measurable g)
    (hi : Integrable (fun x : Point 2 => g (radius x))) :
    Mean.eval φ (angular g) = Mean.eval φ (fun x => g (radius x))/4 := by
  refine tendsto_nhds_unique_of_eventuallyEq (Mean.profile_limit φ (angular_integrable hg hi))
    ((Mean.profile_limit φ hi).div_const 4) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  let G := fun r => g r * along φ ε r
  have hm : Measurable G := hg.mul (along_continuous φ hp).measurable
  have he : (fun x : Point 2 => g (radius x) * profile φ ε x) = fun x => G (radius x) := by
    funext x
    unfold G
    rw [h.along_eq hp x]
  have hi' : Integrable (fun x : Point 2 => G (radius x)) :=
    he ▸ Mean.profile_integrable φ hp hi
  have hh : (fun x : Point 2 => angular g x * profile φ ε x) = angular G := by
    funext x
    by_cases hx : x ∈ future
    · rw [angular,angular,indicator_of_mem hx,indicator_of_mem hx]
      unfold G
      rw [h.along_eq hp x]
      ring
    rw [angular,angular,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  rw [hh,he]
  exact average hm hi' (angular_integrable hm hi')

theorem strip_eval (h : Invariant φ) (hg : Continuous g)
    (hi : Integrable (fun x : Point 2 => g (radius x)))
    (hi' : Integrable (fun x : Point 2 => g (radius x)/(2*radius x)))
    (hr : IntegrableOn (fun r => r*g r) (Ioi (0:ℝ))) (hb : ∀ r, |g r| ≤ C) (hs : 0 < s) :
    |Mean.eval φ (strip s g) - s * Mean.eval φ (fun x => g (radius x)/(2*radius x))| ≤
      2*π*(C*‖φ‖)*s^3 := by
  have h₁ := Mean.profile_limit φ (strip_integrable s hi)
  have h₂ := Mean.profile_limit φ hi'
  refine le_of_tendsto (h₁.sub (h₂.const_mul s)).abs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  let G := fun r => g r * along φ ε r
  have hm := hg.mul (along_continuous φ hp)
  have hiG : IntegrableOn (fun r => r*G r) (Ioi (0:ℝ)) := by
    refine (hr.norm.mul_const ‖φ‖).mono'
      (continuous_id.mul hm).aestronglyMeasurable (.of_forall fun r => ?_)
    change ‖r * (g r * along φ ε r)‖ ≤ ‖r*g r‖ * ‖φ‖
    rw [← mul_assoc,norm_mul,Real.norm_eq_abs (along φ ε r)]
    exact mul_le_mul_of_nonneg_left (Mean.profile_bound _ hp _) (norm_nonneg _)
  have hbG (r) : |G r| ≤ C*‖φ‖ := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul (hb _) (Mean.profile_bound _ hp _) (abs_nonneg _) ((abs_nonneg _).trans (hb r))
  have he : (fun x : Point 2 => g (radius x)/(2*radius x) * profile φ ε x) =
      fun x => G (radius x)/(2*radius x) := by
    funext x
    unfold G
    rw [h.along_eq hp x]
    ring
  have hh : (fun x : Point 2 => strip s g x * profile φ ε x) = strip s G := by
    funext x
    by_cases hx : x ∈ (fun y : Point 2 => y 0) ⁻¹' Ioc 0 s
    · rw [strip,strip,indicator_of_mem hx,indicator_of_mem hx]
      unfold G
      rw [h.along_eq hp x]
    rw [strip,strip,indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  have hi'' : Integrable (strip s G) := hh ▸ Mean.profile_integrable φ hp (strip_integrable s hi)
  rw [hh,he]
  exact strip_error hiG hi'' hbG hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
end

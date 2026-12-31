module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Guard
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The charge on the unit annulus, with the three powers of
the change of volume and one power of the normal velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Metric
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.WardFlux (specialField special_smooth)
open Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open scoped Topology ContDiff

open Radial.Cylinder (Flat)

variable (ρ : CubeAction) {d D : ℝ} {T : Point 2 → Tensor} {k : Fin 3}

def weight (x : Point 2) (k i j : Fin 3) : ℝ :=
  fderiv ℝ disc x (QFTInfra.CFT.axis i) * specialField x k j

def component (ρ : CubeAction) (T : Point 2 → Tensor) (d : ℝ) (k : Fin 3) (x : Point 2) : ℝ :=
  sign ρ k * ∑ i, ∑ j, weight x (ρ.1 k) (ρ.1 i) (ρ.1 j) *
    (sign ρ i * sign ρ j * T (frame ρ (d • x)) i j)

def profile (ρ : CubeAction) (T : Point 2 → Tensor) (d : ℝ) (k : Fin 3) (x : Point 2) : ℝ :=
  d^3 * density T (fun y => specialField y k) (shell ρ d) (frame ρ (d • x))

theorem field_scale (hd : 0 < d) (x : Point 2) (k j : Fin 3) :
    specialField (d • x) k j = d^2 * specialField x k j := by
  simp only [specialField,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Stress.Geometry.radius_smul hd.le]
  ring

theorem profile_eq (hd : 0 < d) (T : Point 2 → Tensor) (k : Fin 3) (x : Point 2) :
    profile ρ T d k x = d^4 * component ρ T d k x := by
  simp only [profile,component,density,weight,shell_gradient ρ hd,frame_field,
    field_scale hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem profile_zero (hd : 0 < d) {x : Point 2} (hx : x ∉ region 1 1) :
    profile ρ T d k x = 0 := by
  unfold profile
  rw [image_eq_zero_of_notMem_tsupport (f := density _ _ _) ?_,mul_zero]
  intro he
  have hy := shell_support ρ hd le_rfl (density_support _ _ _ he)
  rw [region,Set.mem_ofPred_eq,frame_norm,norm_smul,Real.norm_of_nonneg hd.le] at hy
  apply hx
  exact ⟨(mul_le_mul_iff_right₀ hd).mp (by simpa using hy.1),
    (mul_le_mul_iff_right₀ hd).mp (by rw [mul_one,mul_comm d 2]; exact hy.2)⟩

theorem profile_integrable (hd : 0 < d) (hD : d ≤ D)
    (h : Flat T (fun y => specialField y k) (region d D)) :
    Integrable (profile ρ T d k) := by
  have hc := density_continuous (shell_smooth ρ d) (special_smooth k).continuous fun y hy =>
    h.continuous y (shell_support ρ hd hD hy)
  have hi : Continuous (profile ρ T d k) :=
    continuous_const.mul (hc.comp ((frame ρ).continuous.comp (continuous_id.const_smul d)))
  refine hi.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall 0 (2:ℝ)) fun x hx => profile_zero ρ hd fun he => hx ?_)
  rw [mem_closedBall,dist_zero_right]
  simpa only [mul_one] using he.2

theorem integral_profile (hd : 0 < d) (hD : d ≤ D)
    (h : Flat T (fun y => specialField y k) (region d D)) :
    (∫ x, profile ρ T d k x) = charge T (fun y => specialField y k) (enlarge D) := by
  let f := density T (fun y => specialField y k) (shell ρ d)
  have hp : MeasurePreserving (Grid.Cube.point ρ.1 ρ.2) volume volume :=
    Root.Frame.turn_preserving _
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => f (frame ρ (d • x))) hd.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [smul_inv_smul₀ hd.ne',hdim,smul_eq_mul] at he
  rw [sweep ρ hd hD (special_smooth k).continuous h]
  exact (integral_const_mul _ _).trans (he.symm.trans (hp.integral_comp' f))

theorem mean_charge (hd : 0 < d) (hD : d ≤ D)
    (h : Flat T (fun y => specialField y k) (region d D)) :
    (∫ x, mean (fun σ => profile σ T d k x)) =
      charge T (fun y => specialField y k) (enlarge D) := by
  simp only [mean,integral_const_mul,integral_finsetSum _ fun σ _ => profile_integrable σ hd hD h,
    integral_profile _ hd hD h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end

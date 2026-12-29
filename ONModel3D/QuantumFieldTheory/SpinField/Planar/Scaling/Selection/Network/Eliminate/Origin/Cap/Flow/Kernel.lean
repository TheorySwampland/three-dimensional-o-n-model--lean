module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The strain of the blended velocity, read in the original coordinates,
is an active kernel of total mass `L/ρ`. It vanishes near stored slots
and outside the zone where a further slot may be placed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready total inverse shear strain velocity_smooth killing)
open Packing (sites radius Admits)
open Stress.WardFlux (jac)
open Stress.WardFlux.Single (Killing)
open QFTInfra.Foundation QFTInfra.CFT Filter
open scoped Classical Topology ContDiff

variable {S : Finset (Point 2)} {s : Slots} {x y : Point 2} {ρ t J : ℝ}
    {V W : Point 2 → Point 2} {a b : Fin 3}

theorem shear_congr (h : V =ᶠ[𝓝 x] W) : shear V x = shear W x := by
  have he (a b) : jac V x a b = jac W x a b := by
    have hh : (fun z => V z a) =ᶠ[𝓝 x] fun z => W z a := h.mono fun z hz => congrFun hz a
    rw [jac,jac,hh.fderiv_eq]
  have hs : strain V x = strain W x := by
    ext a b
    simp only [strain,Matrix.of_apply,he]
  rw [shear,shear,hs]

theorem shear_killing (h : Killing V) (x : Point 2) : shear V x = 0 := by
  obtain ⟨d,hd⟩ := h x
  have hs : strain V x = (d/2) • (1 : Stress.Tensor) := by
    ext a b
    rw [strain,Matrix.of_apply,hd,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split_ifs <;> ring
  rw [shear,hs,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,
    show d/2*((3:ℕ):ℝ)/3 = d/2 by push_cast; ring,sub_self]

theorem shear_const (c x : Point 2) : shear (fun _ => c) x = 0 := by
  refine shear_killing (fun z => ⟨0,fun a b => ?_⟩) x
  have hz (i j) : jac (fun _ : Point 2 => c) z i j = 0 := by
    change fderiv ℝ (fun _ : Point 2 => c i) z (axis j) = 0
    rw [fderiv_const_apply]
    rfl
  rw [hz,hz,add_zero,ite_self]

theorem jac_le (hV : DifferentiableAt ℝ V x) (a b : Fin 3) :
    |jac V x a b| ≤ ‖fderiv ℝ V x‖ := by
  have he : jac V x a b = fderiv ℝ V x (axis b) a := by
    rw [jac,(hasFDerivAt_pi'.mp hV.hasFDerivAt a).fderiv]
    rfl
  rw [he,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ a).trans (((fderiv ℝ V x).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (axis_le b)))

theorem shear_le (h : ∀ a b, |jac V x a b| ≤ J) (a b : Fin 3) : |shear V x a b| ≤ 2*J := by
  have hs (a b) : |strain V x a b| ≤ J := by
    rw [strain,Matrix.of_apply,abs_div,abs_two]
    have := (abs_add_le (jac V x a b) (jac V x b a)).trans (add_le_add (h a b) (h b a))
    linarith only [this]
  have ht : |(strain V x).trace / 3 * (1 : Stress.Tensor) a b| ≤ J := by
    have hJ := (abs_nonneg _).trans (hs 0 0)
    have h₁ : |(1 : Stress.Tensor) a b| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h₂ : |(strain V x).trace / 3| ≤ J := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),div_le_iff₀ (by norm_num)]
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hs i i).trans_eq ?_)
      simp [mul_comm]
    rw [abs_mul]
    exact (mul_le_mul h₂ h₁ (abs_nonneg _) hJ).trans_eq (mul_one J)
  rw [shear,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact (abs_sub ..).trans ((add_le_add (hs a b) ht).trans_eq (by ring))

theorem det_bound {L : Point 2 →L[ℝ] Point 2}
    (h : ‖L - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 1/8) : |L.det| ≤ 12 := by
  have hn : ‖L‖ ≤ 9/8 := by
    have h₁ := norm_le_norm_sub_add L (ContinuousLinearMap.id ℝ (Point 2))
    have h₂ : ‖ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h,h₁,h₂]
  have he (i j : Fin 3) : AbsoluteValue.abs (LinearMap.toMatrix' L.toLinearMap i j) ≤ (9/8:ℝ) := by
    rw [LinearMap.toMatrix'_apply,AbsoluteValue.abs_apply,← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ i).trans ((L.le_opNorm _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (axis_le j)).trans hn
  have := Matrix.det_le he
  rw [AbsoluteValue.abs_apply,Fintype.card_fin] at this
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix']
  refine this.trans ?_
  norm_num [Nat.factorial]

/-- The coefficient of the entry `j` of the next slot at `y`. -/
def kernel (S : Finset (Point 2)) (ρ t : ℝ) (y : Point 2) (j : Entry) : ℝ :=
  |(fderiv ℝ (total (t*ρ⁻¹)) y).det| * shear (rigid S ρ t) (total (t*ρ⁻¹) y) j.1 j.2

theorem kernel_flat (h : Ready ρ t) (hy : ¬ Admits fraction S y) (j : Entry) :
    kernel S ρ t y j = 0 := by
  unfold Admits at hy
  push Not at hy
  obtain ⟨x,hx,hd⟩ := hy
  rw [kernel,shear_congr (rigid_eventually h (v := fun _ => drift ρ t x) (blend_constant hx hd)),
    shear_const,Matrix.zero_apply,mul_zero]

theorem kernel_zone (h : Ready ρ t) (hy : ¬ Zone S y) (j : Entry) : kernel S ρ t y j = 0 := by
  unfold Zone at hy
  push Not at hy
  obtain ⟨hn,hx⟩ := hy
  have hb : blend S (drift ρ t) =ᶠ[𝓝 y] drift ρ t := by
    have : ∀ᶠ z in 𝓝 y, ∀ x ∈ S, (1/8:ℝ)*radius S x < dist z x :=
      (eventually_all_finset S).mpr fun x hx' =>
        ((continuous_id.dist (continuous_const (y := x))).tendsto y).eventually_const_lt (hx x hx')
    exact this.mono fun z hz => blend_far fun x hx => (hz x hx).le
  by_cases hi : ‖y‖ < 59
  · have hv : blend S (drift ρ t) =ᶠ[𝓝 y] (fun _ => (0 : Point 2)) ∘ total (t*ρ⁻¹) := by
      filter_upwards [hb,(continuous_norm.tendsto y).eventually_lt_const hi] with z hz hz'
      rw [hz,drift,base_inner (by linarith only [hz']),zero_smul]
      rfl
    rw [kernel,shear_congr (rigid_eventually h hv),shear_const,Matrix.zero_apply,mul_zero]
  have ho := hn (not_lt.mp hi)
  have hv : blend S (drift ρ t) =ᶠ[𝓝 y] velocity ρ ∘ total (t*ρ⁻¹) := by
    filter_upwards [hb,(continuous_norm.tendsto y).eventually_const_lt ho] with z hz hz'
    rw [hz,drift,base_outer (by linarith only [hz']),one_smul]
    rfl
  rw [kernel,shear_congr (rigid_eventually h hv),shear_killing (killing ρ),Matrix.zero_apply,mul_zero]

theorem rigid_derivative :
    ∃ C > (0:ℝ), ∀ ρ > (0:ℝ), ∀ t : ℝ, Ready ρ t → ∀ S : Finset (Point 2),
      (∀ x ∈ S, x ∈ region (Point 2)) → ∀ y ∈ region (Point 2),
        ‖fderiv ℝ (rigid S ρ t) (total (t*ρ⁻¹) y)‖ ≤ C/ρ := by
  obtain ⟨A,hA⟩ := control (Point 2)
  obtain ⟨B,hB,hb⟩ := drift_lipschitz
  have hA₀ := hA.nonneg
  refine ⟨2*((A+2)*B),by positivity,fun ρ hρ t h S hS y hy => ?_⟩
  have hball (z : Point 2) (hz : z ∈ region (Point 2)) : z ∈ Metric.ball (0:Point 2) 78 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith only [hz.2]
  have hd := blend_derivative hA (div_nonneg hB.le hρ.le) (fun x hx => hball x (hS x hx))
    (hb ρ hρ t h) (Metric.isOpen_ball.mem_nhds (hball y hy))
  obtain ⟨D,hD⟩ := h.close.regular y
  have hc := fderiv_comp y ((rigid_smooth h S).differentiable (by simp) (total (t*ρ⁻¹) y))
    (h.close.smooth.differentiable (by simp) y)
  rw [rigid_pull h,hD.fderiv] at hc
  have hK : 0 ≤ (A+2)*(B/ρ) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  obtain ⟨u,rfl⟩ := D.surjective w
  have hn := (h.close y).2.2
  rw [hD.fderiv] at hn
  have hu : ‖u‖ ≤ 2*‖D u‖ := by
    have h₁ := ((D : Point 2 →L[ℝ] Point 2) - ContinuousLinearMap.id ℝ _).le_of_opNorm_le hn u
    have h₂ := norm_le_norm_sub_add u (D u)
    rw [norm_sub_rev] at h₂
    change ‖D u - u‖ ≤ 1/8*‖u‖ at h₁
    linarith only [h₁,h₂,norm_nonneg u]
  have he : fderiv ℝ (rigid S ρ t) (total (t*ρ⁻¹) y) (D u) = fderiv ℝ (blend S (drift ρ t)) y u :=
    (DFunLike.congr_fun hc u).symm
  rw [he]
  refine ((fderiv ℝ (blend S (drift ρ t)) y).le_of_opNorm_le hd u).trans
    ((mul_le_mul_of_nonneg_left hu hK).trans_eq (by ring))

theorem active :
    ∃ L > (0:ℝ), ∀ ρ > (0:ℝ), ∀ t : ℝ, Ready ρ t → ∀ s : Slots,
      Packing.History fraction s → Reached s →
        Packing.Active area fraction (L/ρ) s (kernel (sites s) ρ t) := by
  obtain ⟨C,hC,hc⟩ := rigid_derivative
  refine ⟨9*(12*(2*C)),by positivity,fun ρ hρ t h s hh hs => ?_⟩
  refine .of_forall fun y => ⟨?_,fun hn j => kernel_flat h hn j⟩
  by_cases hz : Zone (sites s) y
  · have hy := hs.zone hh hz
    have hJ := hc ρ hρ t h (sites s) (hs.inside hh) y hy
    have hk (j : Entry) : |kernel (sites s) ρ t y j| ≤ 12*(2*(C/ρ)) := by
      rw [kernel,abs_mul,abs_abs]
      refine mul_le_mul (det_bound (h.close y).2.2) (shear_le (fun a b => (jac_le
        ((rigid_smooth h _).differentiable (by simp) _) a b).trans hJ) _ _)
        (abs_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum fun j _ => hk j).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  simp only [kernel_zone h hz,abs_zero,Finset.sum_const_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end

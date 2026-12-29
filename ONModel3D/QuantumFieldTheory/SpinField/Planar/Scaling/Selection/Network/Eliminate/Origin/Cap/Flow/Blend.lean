module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A vector field is replaced by its value at each stored slot. The
replacement is exact on the protected ball, and a Lipschitz field keeps
its bound up to a fixed factor, whatever the distances between slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell
open Packing (radius radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset E} {g : E → F} {x y z : E} {A B : ℝ} {U : Set E}

def blend (S : Finset E) (g : E → F) (y : E) : F :=
  g y + ∑ x ∈ S, mask S x y • (g x - g y)

theorem blend_smooth (S : Finset E) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (blend S g) :=
  hg.add (ContDiff.sum fun x _ => (mask_smooth S x).smul (contDiff_const.sub hg))

theorem blend_single (hx : x ∈ S) (h : dist y x ≤ (1/8:ℝ)*radius S x) :
    blend S g y = g y + mask S x y • (g x - g y) := by
  unfold blend
  rw [Finset.sum_eq_single_of_mem x hx]
  intro z hz hne
  rw [mask_far (separated hx hz hne h).le,zero_smul]

theorem blend_far (h : ∀ x ∈ S, (1/8:ℝ)*radius S x ≤ dist y x) : blend S g y = g y := by
  unfold blend
  rw [Finset.sum_eq_zero fun x hx => by rw [mask_far (h x hx),zero_smul],add_zero]

/-- On the protected ball the field is the constant value at the slot. -/
theorem blend_near (hx : x ∈ S) (h : dist y x ≤ fraction * radius S x) :
    blend S g y = g x := by
  have ht := mul_le_mul_of_nonneg_right (by norm_num [fraction] : fraction ≤ (1/8:ℝ))
    (radius_pos S x).le
  rw [blend_single hx (h.trans ht),mask_near h,one_smul,add_sub_cancel]

theorem blend_constant (hx : x ∈ S) (h : dist y x < fraction * radius S x) :
    blend S g =ᶠ[𝓝 y] fun _ => g x := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr h)] with z hz
  exact blend_near hx (Metric.mem_ball.mp hz).le

theorem blend_site (hx : x ∈ S) : blend S g =ᶠ[𝓝 x] fun _ => g x :=
  blend_constant hx ((dist_self x).trans_lt (mul_pos fraction_pos (radius_pos S x)))

private theorem away (S : Finset E) (y : E) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ S, (1/8:ℝ)*radius S x < dist y x → mask S x z = 0 := by
  refine (eventually_all_finset S).mpr fun x _ => ?_
  by_cases hx : (1/8:ℝ)*radius S x < dist y x
  · filter_upwards [((continuous_id.dist (continuous_const (y := x))).tendsto y).eventually_const_lt hx]
      with z hz _
    exact mask_far (show (1/8:ℝ)*radius S x ≤ dist z x from hz.le)
  exact .of_forall fun _ he => False.elim (hx he)

theorem blend_local (h : Control E A) (hB : 0 ≤ B) (hS : ∀ x ∈ S, x ∈ U)
    (hg : ∀ y ∈ U, ∀ z ∈ U, ‖g y - g z‖ ≤ B * dist y z) (hy : U ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, ‖blend S g z - blend S g y‖ ≤ ((A+2)*B) * dist z y := by
  have hyU := mem_of_mem_nhds hy
  filter_upwards [away S y,hy] with z hz hzU
  have hb := hg z hzU y hyU
  by_cases he : ∃ x ∈ S, dist y x ≤ (1/8:ℝ)*radius S x
  · obtain ⟨x,hx,hd⟩ := he
    have hr := radius_pos S x
    have hsum (w : E) (hw : ∀ v ∈ S, v ≠ x → mask S v w = 0) :
        blend S g w = g w + mask S x w • (g x - g w) := by
      unfold blend
      rw [Finset.sum_eq_single_of_mem x hx]
      exact fun v hv hne => by rw [hw v hv hne,zero_smul]
    have hoff (v : E) (hv : v ∈ S) (hne : v ≠ x) := separated hx hv hne hd
    rw [hsum z fun v hv hne => hz v hv (hoff v hv hne),
      hsum y fun v hv hne => mask_far (hoff v hv hne).le]
    have hs : g z + mask S x z • (g x - g z) - (g y + mask S x y • (g x - g y)) =
        (g z - g y) + ((mask S x z - mask S x y) • (g x - g y) + mask S x z • (g y - g z)) := by
      module
    have hx' : ‖g x - g y‖ ≤ B*radius S x := (hg x (hS x hx) y hyU).trans
      (mul_le_mul_of_nonneg_left (by rw [dist_comm]; linarith only [hd,hr]) hB)
    have h₁ : ‖(mask S x z - mask S x y) • (g x - g y)‖ ≤ (A*B) * dist z y := by
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul (h.mask S x z y) hx' (norm_nonneg _)
        (mul_nonneg h.nonneg (by positivity))).trans_eq ?_
      field_simp
    have h₂ : ‖mask S x z • (g y - g z)‖ ≤ B * dist z y := by
      rw [norm_smul,Real.norm_eq_abs,norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le S x z)).trans hb
    rw [hs]
    refine (norm_add_le ..).trans ((add_le_add hb ((norm_add_le ..).trans
      (add_le_add h₁ h₂))).trans_eq (by ring))
  push Not at he
  have hf (w : E) (hw : ∀ v ∈ S, mask S v w = 0) : blend S g w = g w := by
    unfold blend
    rw [Finset.sum_eq_zero fun v hv => by rw [hw v hv,zero_smul],add_zero]
  rw [hf z fun v hv => hz v hv (he v hv),hf y fun v hv => mask_far (he v hv).le]
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  nlinarith only [mul_nonneg h.nonneg hB,hB]

theorem blend_derivative (h : Control E A) (hB : 0 ≤ B) (hS : ∀ x ∈ S, x ∈ U)
    (hg : ∀ y ∈ U, ∀ z ∈ U, ‖g y - g z‖ ≤ B * dist y z) (hy : U ∈ 𝓝 y) :
    ‖fderiv ℝ (blend S g) y‖ ≤ (A+2)*B := by
  have hA := h.nonneg
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [blend_local h hB hS hg hy] with z hz
  rwa [← dist_eq_norm z y]

theorem blend_flat (h : ¬ Admits fraction S y) : fderiv ℝ (blend S g) y = 0 := by
  unfold Admits at h
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  rw [(blend_constant hx h).fderiv_eq,fderiv_const_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end

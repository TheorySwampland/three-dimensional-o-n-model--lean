module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Moved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A motion which sends a sphere to a horizontal plane. It carries the
inversion in the sphere to the reflection in the plane, together with
the local dilation factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian Filter Metric Matrix
open Critical.Interaction (Kernel)
open Stress (Tensor magneticExtension)
open Stress.Geometry (radius_pos radius_smul radius_neg)
open Current.SpinOne (inversion_twice inversion_similar inversion_sub inversion_radius
  inversion_nonzero reflect)
open Equator.Rigid (normalizedKernel)

variable {c x : Point 2} {ρ σ : ℝ}

def up : Point 2 := Pi.single 2 1

theorem radius_up : radius up = 1 := by simp [up,radius,Fin.sum_univ_three]

/-- Inversion in the sphere around `c` of radius `ρ`. -/
def sphere (c : Point 2) (ρ : ℝ) (hρ : 0 < ρ) : Motion :=
  ⟨c,c,ρ^2,pow_pos hρ 2,1,by simp⟩

/-- The motion which sends this sphere to a horizontal plane and fixes
the unit of length at the center. The pole is the point above or below
the center, according to the sign. -/
def face (c : Point 2) (ρ σ : ℝ) (hρ : 0 < ρ) : Motion :=
  ⟨(σ*ρ) • up,c + (σ*ρ) • up,ρ^2,pow_pos hρ 2,1,by simp⟩

theorem inversion_scale {t : ℝ} (ht : t ≠ 0) (x : Point 2) :
    inversion (t • x) = t⁻¹ • inversion x := by
  have h : radius (t • x)^2 = t^2 * radius x^2 := by
    simp only [radius]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [inversion,inversion,h,smul_smul,smul_smul]
  congr 1
  by_cases hx : radius x = 0
  · simp [hx]
  · field_simp

theorem inversion_up : inversion up = up := by rw [inversion,radius_up]; simp

theorem face_center (hρ : 0 < ρ) (hσ : σ^2 = 1) : (face c ρ σ hρ).map c = 0 := by
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have ht : -(σ*ρ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hs hρ.ne')
  change (σ*ρ) • up + ρ^2 • (1 : Tensor) *ᵥ inversion (c - (c + (σ*ρ) • up)) = 0
  rw [sub_add_cancel_left,← neg_smul,inversion_scale ht,inversion_up,one_mulVec,smul_smul,
    ← add_smul]
  refine (congrArg (· • up) ?_).trans (zero_smul ℝ up)
  field_simp
  linear_combination ρ * hσ

theorem face_weight (hρ : 0 < ρ) (hσ : σ^2 = 1) : (face c ρ σ hρ).weight c = 1 := by
  change ρ^2 / radius (c - (c + (σ*ρ) • up))^2 = 1
  have h : radius (c - (c + (σ*ρ) • up))^2 = ρ^2 := by
    rw [sub_add_cancel_left,radius_neg]
    have h₀ : radius ((σ*ρ) • up)^2 = (σ*ρ)^2 * radius up^2 := by
      simp only [radius]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow]
    rw [h₀,radius_up,one_pow,mul_one,mul_pow,hσ,one_mul]
  rw [h,div_self (pow_pos hρ 2).ne']

/-- The two reflections correspond to each other. -/
theorem face_sphere (hρ : 0 < ρ) (hσ : σ^2 = 1) (hx : x ≠ c) (hq : x ≠ (face c ρ σ hρ).pole) :
    (face c ρ σ hρ).map ((sphere c ρ hρ).map x) = turn (σ*ρ/2) ((face c ρ σ hρ).map x) ∧
      (face c ρ σ hρ).weight ((sphere c ρ hρ).map x) * (sphere c ρ hρ).weight x =
        (face c ρ σ hρ).weight x := by
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have ht : σ*ρ ≠ 0 := mul_ne_zero hs hρ.ne'
  have hr := hρ.ne'
  let q : Point 2 := (σ*ρ) • up
  let u : Point 2 := x - c
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have huq : q ≠ u := fun he => hq (by
    change x = c + q
    rw [he,add_sub_cancel])
  have hq₀ : q ≠ 0 := by
    intro h
    have := congrFun h 2
    simp [q,up,hs,hr] at this
  have hrq : radius q^2 = ρ^2 := by
    have h₀ : radius q^2 = (σ*ρ)^2 * radius up^2 := by
      simp only [q,radius]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow]
    rw [h₀,radius_up,one_pow,mul_one,mul_pow,hσ,one_mul]
  have hiq : ρ^2 • inversion q = q := by
    rw [inversion,hrq,smul_inv_smul₀ (pow_ne_zero 2 hr)]
  have hι : (sphere c ρ hρ).map x - (c + q) = ρ^2 • (inversion u - inversion q) := by
    change c + ρ^2 • (1 : Tensor) *ᵥ inversion u - (c + q) = _
    rw [one_mulVec,add_sub_add_left_eq_sub,smul_sub,hiq]
  have hx' : x - (c + q) = u - q := (sub_sub _ _ _).symm
  have hd : u - q ≠ 0 := sub_ne_zero.mpr huq.symm
  constructor
  · change q + ρ^2 • (1 : Tensor) *ᵥ inversion ((sphere c ρ hρ).map x - (c + q)) =
      turn _ (q + ρ^2 • (1 : Tensor) *ᵥ inversion (x - (c + q)))
    rw [hι,hx',one_mulVec,one_mulVec,inversion_scale (pow_ne_zero 2 hr),inversion_sub hq₀ hu huq,
      smul_inv_smul₀ (pow_ne_zero 2 hr),add_sub_cancel,hrq,reflect,hrq]
    funext i
    have hdot : q ⬝ᵥ inversion (u - q) = (σ*ρ) * inversion (u - q) 2 := by
      simp only [q,up,smul_dotProduct,single_dotProduct,smul_eq_mul,one_mul]
    rw [hdot]
    by_cases hi : i = 2
    · subst hi
      rw [turn_height]
      simp only [q,up,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Pi.single_eq_same,mul_one]
      generalize inversion (u - (σ*ρ) • Pi.single 2 1) 2 = J
      field_simp
      linear_combination (-(2 * ρ * J)) * hσ
    · rw [turn,Function.update_of_ne hi]
      simp only [q,up,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Pi.single_eq_of_ne hi,
        mul_zero,sub_zero,zero_add]
  · change ρ^2 / radius ((sphere c ρ hρ).map x - (c + q))^2 * (ρ^2 / radius u^2) =
      ρ^2 / radius (x - (c + q))^2
    rw [hι,hx',radius_smul (sq_nonneg ρ),inversion_radius hu hq₀]
    have h₁ := (radius_pos hu).ne'
    have h₂ := (radius_pos hq₀).ne'
    have h₃ := (radius_pos hd).ne'
    field_simp
    rw [hrq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pairings across a sphere. A motion sends the sphere to a plane and turns
the inverted pairing into the reflected pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian Filter Metric Matrix
open Critical.Interaction (Kernel)
open Stress (Tensor magneticExtension)
open Stress.Geometry (radius_pos radius_sq)
open Equator.Rigid (normalizedKernel)

variable {c x : Point 2} {ρ σ r : ℝ}

def Inner (c : Point 2) (ρ : ℝ) : Set (Point 2) := {x | x ≠ c ∧ radius (x - c) < ρ}

def Outer (c : Point 2) (ρ : ℝ) : Set (Point 2) := {x | ρ < radius (x - c)}

theorem outer_ne (hρ : 0 < ρ) (hx : x ∈ Outer c ρ) : x ≠ c := by
  rintro rfl
  have h : ρ < radius (x - x) := hx
  rw [sub_self] at h
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  linarith only [h,hz,hρ]

theorem sphere_radius (hρ : 0 < ρ) (hx : x ≠ c) :
    radius ((sphere c ρ hρ).map x - c) = ρ^2 / radius (x - c) :=
  Motion.map_offset (h := sphere c ρ hρ) hx

theorem sphere_inner (hρ : 0 < ρ) (hx : x ∈ Inner c ρ) : (sphere c ρ hρ).map x ∈ Outer c ρ := by
  change ρ < radius _
  have h₁ := radius_pos (sub_ne_zero.mpr hx.1)
  rw [sphere_radius hρ hx.1,lt_div_iff₀ h₁]
  nlinarith only [hx.2,hρ]

theorem sphere_outer (hρ : 0 < ρ) (hx : x ∈ Outer c ρ) : (sphere c ρ hρ).map x ∈ Inner c ρ := by
  have hc := outer_ne hρ hx
  have h₁ := radius_pos (sub_ne_zero.mpr hc)
  have h₂ : ρ < radius (x - c) := hx
  refine ⟨Motion.map_ne (h := sphere c ρ hρ) hc,?_⟩
  rw [sphere_radius hρ hc,div_lt_iff₀ h₁]
  nlinarith only [h₂,hρ]

theorem face_pole (hρ : 0 < ρ) (hσ : σ^2 = 1) : radius ((face c ρ σ hρ).pole - c) = ρ := by
  change radius (c + (σ*ρ) • up - c) = ρ
  rw [add_sub_cancel_left]
  refine (pow_left_inj₀ (radius_nonneg _) hρ.le two_ne_zero).mp ?_
  rw [radius_sq,smul_dotProduct,dotProduct_smul,← radius_sq,radius_up]
  simp only [smul_eq_mul]
  linear_combination ρ^2 * hσ

/-- The sign of the height above the plane tells the side of the sphere. -/
theorem face_height (hρ : 0 < ρ) (hσ : σ^2 = 1) (hq : x ≠ (face c ρ σ hρ).pole) :
    2 * radius (x - (face c ρ σ hρ).pole)^2 * ((face c ρ σ hρ).map x 2 - σ*ρ/2) =
      σ * ρ * (radius (x - c)^2 - ρ^2) := by
  let u : Point 2 := x - c
  have hx : x - (face c ρ σ hρ).pole = u - (σ*ρ) • up := (sub_sub _ _ _).symm
  have h₁ := (Motion.offset hq).ne'
  have hm : (face c ρ σ hρ).map x 2 = σ*ρ +
      ρ^2 * ((radius (x - (face c ρ σ hρ).pole)^2)⁻¹ * (u 2 - σ*ρ)) := by
    change ((σ*ρ) • up + ρ^2 • (1 : Tensor) *ᵥ inversion (x - (face c ρ σ hρ).pole)) 2 = _
    rw [one_mulVec,inversion]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,up,Pi.single_eq_same,mul_one]
    rw [hx]
    simp only [up,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one]
  have hd : radius (x - (face c ρ σ hρ).pole)^2 = radius u^2 - 2*(σ*ρ)*u 2 + ρ^2 := by
    have h₁ : u ⬝ᵥ up = u 2 := by rw [up,dotProduct_single,mul_one]
    have h₂ : up ⬝ᵥ up = 1 := by rw [← radius_sq,radius_up,one_pow]
    rw [hx,radius_sq,radius_sq]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,h₁,h₂,
      dotProduct_comm up u]
    linear_combination ρ^2 * hσ
  have he : 2 * radius (x - (face c ρ σ hρ).pole)^2 * ((face c ρ σ hρ).map x 2 - σ*ρ/2) =
      σ*ρ*radius (x - (face c ρ σ hρ).pole)^2 + 2*ρ^2*(u 2 - σ*ρ) := by
    rw [hm]
    field_simp
    ring
  rw [he,hd]
  change _ = σ*ρ*(radius u^2 - ρ^2)
  linear_combination (-(2 * ρ^2 * u 2)) * hσ

theorem face_side (hρ : 0 < ρ) (hσ : σ^2 = 1) {U : Set (Point 2)}
    (hU : ∀ x ∈ U, x ≠ (face c ρ σ hρ).pole ∧ σ * (radius (x - c)^2 - ρ^2) < 0) :
    ∀ y ∈ (face c ρ σ hρ).map '' U, y 2 < σ*ρ/2 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hq,hs⟩ := hU x hx
  have h := face_height hρ hσ hq
  have h₁ := pow_pos (Motion.offset hq) 2
  by_contra hn
  have h₂ := mul_nonneg (mul_nonneg two_pos.le h₁.le) (sub_nonneg.mpr (not_lt.mp hn))
  nlinarith only [h,h₂,mul_neg_of_neg_of_pos hs hρ]

namespace Table

variable {K : Kernel 2} {Δ : ℝ} {U : Set (Point 2)} {S T : Table}

/-- The points of one side of the sphere. -/
def Side (c : Point 2) (ρ σ : ℝ) (U : Set (Point 2)) : Prop :=
  ∀ x ∈ U, x ≠ c ∧ σ * (radius (x - c)^2 - ρ^2) < 0

theorem Side.pole (h : Side c ρ σ U) (hρ : 0 < ρ) (hσ : σ^2 = 1) (hx : x ∈ U) :
    x ≠ (face c ρ σ hρ).pole := by
  rintro rfl
  have := (h _ hx).2
  rw [face_pole hρ hσ,sub_self,mul_zero] at this
  exact this.false

theorem side_inner : Side c ρ 1 (Inner c ρ) := fun x hx => ⟨hx.1,by
  have h₁ := pow_lt_pow_left₀ hx.2 (radius_nonneg _) two_ne_zero
  linarith only [h₁]⟩

theorem side_outer (hρ : 0 < ρ) : Side c ρ (-1) (Outer c ρ) := fun x hx => ⟨outer_ne hρ hx,by
  have h₂ : ρ < radius (x - c) := hx
  have h₁ := pow_lt_pow_left₀ h₂ hρ.le two_ne_zero
  linarith only [h₁]⟩

theorem side_apart (hρ : 0 < ρ) (hU : Side c ρ σ U) :
    Disjoint U ((sphere c ρ hρ).map '' U) := by
  refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
  have h₁ := (hU x hx).2
  have h₂ := (hU y hy).2
  have hy' := radius_pos (sub_ne_zero.mpr (hU y hy).1)
  have hr := sphere_radius hρ (hU y hy).1
  rw [he] at hr
  have h₃ : radius (x - c)^2 * radius (y - c)^2 = ρ^2 * ρ^2 := by
    rw [hr]
    field_simp
  have h₄ : (radius (x - c)^2 - ρ^2) * radius (y - c)^2 = -ρ^2 * (radius (y - c)^2 - ρ^2) := by
    linear_combination h₃
  have h₅ : σ * (radius (x - c)^2 - ρ^2) * radius (y - c)^2 =
      -ρ^2 * (σ * (radius (y - c)^2 - ρ^2)) := by linear_combination σ * h₄
  have h₆ := mul_neg_of_neg_of_pos h₁ (pow_pos hy' 2)
  have h₇ := mul_neg_of_pos_of_neg (pow_pos hρ 2) h₂
  linarith only [h₅,h₆,h₇]

theorem act_twice (hρ : 0 < ρ) (hU : ∀ x ∈ U, x ≠ c) (hT : T ∈ Clean U) :
    act Δ (sphere c ρ hρ) (act Δ (sphere c ρ hρ) T) = T := by
  rw [act,push_push]
  have he : (sphere c ρ hρ).inverse = sphere c ρ hρ := by
    simp only [Motion.inverse,sphere,transpose_one]
  refine push_id hT (fun x hx => ?_) fun x hx => ?_
  · have h := Motion.inverse_map (h := sphere c ρ hρ) (hU x hx)
    rwa [he] at h
  · have h := Motion.inverse_weight (h := sphere c ρ hρ) (hU x hx)
    rw [he] at h
    have h₁ := Motion.weight_pos (h := sphere c ρ hρ) (hU x hx)
    have h₂ := Motion.weight_pos (h := sphere c ρ hρ)
      (Motion.map_ne (h := sphere c ρ hρ) (hU x hx))
    rw [← Real.mul_rpow h₁.le h₂.le,mul_comm,h,Real.one_rpow]

/-- The pairing across a sphere equals the pairing across a plane. -/
theorem value_face (hK : (magneticExtension K).IsConformal fun _ => Δ) (hρ : 0 < ρ)
    (hσ : σ^2 = 1) (hU : Side c ρ σ U) (hS : S ∈ Clean U) (hT : T ∈ Clean U) :
    value K (S * act Δ (sphere c ρ hρ) T) = value K (act Δ (face c ρ σ hρ) S *
      reflect (σ*ρ/2) (act Δ (face c ρ σ hρ) T)) := by
  have hc : (sphere c ρ hρ).pole ∉ U := fun h => (hU _ h).1 rfl
  have hm := clean_mul hS (clean_act (Δ := Δ) (sphere c ρ hρ) hT hc) (side_apart hρ hU)
  have hpole : (face c ρ σ hρ).pole ∉ U ∪ (sphere c ρ hρ).map '' U := by
    rintro (h | ⟨y,hy,he⟩)
    · exact hU.pole hρ hσ h rfl
    have hr := sphere_radius hρ (hU y hy).1
    rw [he,face_pole hρ hσ] at hr
    have hy' := radius_pos (sub_ne_zero.mpr (hU y hy).1)
    rw [eq_div_iff hy'.ne',sq] at hr
    have h₁ := (hU y hy).2
    rw [mul_left_cancel₀ hρ.ne' hr,sub_self,mul_zero] at h₁
    exact h₁.false
  rw [← value_act hK (face c ρ σ hρ) hm hpole,map_mul]
  have h₁ : act Δ (face c ρ σ hρ) (act Δ (sphere c ρ hρ) T) =
      push ((face c ρ σ hρ).map ∘ (sphere c ρ hρ).map) (fun x => (sphere c ρ hρ).weight x^Δ *
        (face c ρ σ hρ).weight ((sphere c ρ hρ).map x)^Δ) T := push_push _ _ _ _ T
  have h₂ : reflect (σ*ρ/2) (act Δ (face c ρ σ hρ) T) =
      push (turn (σ*ρ/2) ∘ (face c ρ σ hρ).map) (fun x => (face c ρ σ hρ).weight x^Δ * 1) T :=
    push_push _ _ _ _ T
  have h₃ : act Δ (face c ρ σ hρ) (act Δ (sphere c ρ hρ) T) =
      reflect (σ*ρ/2) (act Δ (face c ρ σ hρ) T) := by
    rw [h₁,h₂]
    refine push_congr hT (fun x hx => ?_) fun x hx => ?_
    · exact (face_sphere hρ hσ (hU x hx).1 (hU.pole hρ hσ hx)).1
    · have h := (face_sphere hρ hσ (hU x hx).1 (hU.pole hρ hσ hx)).2
      have h₁ := Motion.weight_pos (h := sphere c ρ hρ) (hU x hx).1
      have h₂ : 0 < (face c ρ σ hρ).weight ((sphere c ρ hρ).map x) :=
        Motion.weight_pos fun he => hpole (Or.inr ⟨x,hx,he⟩)
      rw [mul_one,← h,Real.mul_rpow h₂.le h₁.le,mul_comm]
  rw [h₃]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end

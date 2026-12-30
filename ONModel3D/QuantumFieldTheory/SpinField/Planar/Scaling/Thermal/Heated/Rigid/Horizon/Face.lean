module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A word in the unit ball and its reflection in a distant
coordinate plane. The mutual distances of the reflected slots
do not depend on the distance to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open Stress.Insertion (orderedWeight)

def image (h : ℝ) (x : Point 2) : Point 2 := fun i => if i = 2 then 2*h-x i else x i

theorem image_injective (h : ℝ) : Function.Injective (image h) := by
  intro x y he
  funext i
  have hi := congrFun he i
  by_cases hi' : i = 2 <;> simpa [image,hi'] using hi

theorem image_distance (h : ℝ) (x y : Point 2) :
    radius (image h x - image h y) = radius (x-y) := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 2
  · simp only [Pi.sub_apply,image,hi,ite_true]
    ring
  simp [image,hi]

theorem image_radius (hh : 2 ≤ h) {x : Point 2} (hx : radius x < 1) :
    h ≤ radius (image h x) := by
  have hx' := (norm_le_pi_norm x 2).trans_lt ((Collision.norm_le_radius x).trans_lt hx)
  have he := (norm_le_pi_norm (image h x) 2).trans (Collision.norm_le_radius _)
  rw [Real.norm_eq_abs] at hx' he
  change |2*h-x 2| ≤ radius (image h x) at he
  exact (show h ≤ |2*h - x 2| from
    (show h ≤ 2*h-x 2 by linarith only [hh,(abs_lt.mp hx').2]).trans (le_abs_self _)) |>.trans he

theorem separated (hh : 2 ≤ h) (a b : Word) :
    Function.Injective (Fin.append a.point (image h ∘ b.point)) := by
  refine Fin.append_injective_iff.mpr ⟨a.distinct,(image_injective h).comp b.distinct,?_⟩
  intro i j he
  exact ((a.inside i).trans_le ((one_le_two.trans hh).trans
    (image_radius hh (b.inside j)))).ne (congrArg radius he)

theorem scale_unit (hh : 2 ≤ h) : UnitRadius (2/h) :=
  ⟨by positivity,(div_le_one (by positivity)).mpr hh⟩

theorem image_far (hh : 2 ≤ h) (a : Word) (i : Fin a.length) :
    2 ≤ 2/h * radius ((image h ∘ a.point) i - 0) := by
  rw [sub_zero,Function.comp_apply]
  refine le_trans (le_of_eq (mul_div_cancel₀ 2 (by positivity : h ≠ 0)).symm) ?_
  rw [mul_comm h]
  exact mul_le_mul_of_nonneg_left (image_radius hh (a.inside i)) (by positivity)

def cost (Δ : ℝ) (a : Word) :=
  ∏ i, (2 + ∑ j ∈ Finset.univ.filter (i < ·), radius (a.point i - a.point j)^(-2*Δ))

theorem price (hh : 2 ≤ h) (hΔ : 0 ≤ Δ) (a : Word) :
    orderedWeight Δ 0 (image h ∘ a.point) ≤ cost Δ a := by
  unfold orderedWeight cost
  simp only [Function.comp_apply,sub_zero,image_distance]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have h₁ : 0 ≤ radius (image h (a.point i)) := Real.sqrt_nonneg _
    have h₂ (j) : 0 ≤ radius (a.point i - a.point j) := Real.sqrt_nonneg _
    exact add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg h₁ _))
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (h₂ j) _)
  have ht := Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_two.trans hh).trans (image_radius hh (a.inside i))) (neg_nonpos.mpr hΔ)
  exact add_le_add (by linarith only [ht]) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end

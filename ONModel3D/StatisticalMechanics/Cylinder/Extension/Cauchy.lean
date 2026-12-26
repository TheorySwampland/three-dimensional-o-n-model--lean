module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Derivative

/-! Use a disk of radius L to the power minus three halves across L successive transfers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

variable {R : Action N d} {p : Option Momentum} {F : Carrier d →ₗ[ℂ] Wave N L}

variable {D : Module.End ℂ (Carrier d)}

def radius (L : ℕ+) : ℝ := 1 / (L.val * Real.sqrt L.val)

theorem radius_pos (L : ℕ+) : 0 < radius L := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  unfold radius
  positivity

theorem radius_le (L : ℕ+) : radius L ≤ 1 := by
  have hL : (1 : ℝ) ≤ L.val := by exact_mod_cast L.pos
  have hs : 1 ≤ Real.sqrt L.val := Real.one_le_sqrt.mpr hL
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le hL hs)

theorem expense (β : ℝ) (L : ℕ+) :
    Real.exp (2 * β * (L.val : ℝ)^2 * (radius L)^2)^L.val = Real.exp (2 * β) := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  rw [← Real.exp_natCast_mul, radius, div_pow, mul_pow, Real.sq_sqrt hL.le]
  congr 1
  field_simp

theorem Weight.boundary (hf : Weight β b f) (hβ : 0 ≤ β) (h : i ≠ j)
    (hg : Below f A g) (s : Layer N L) (z : ℂ) (hz : z ∈ Metric.sphere 0 (radius L)) :
    ‖entry β (turn h) g s z‖ ≤ Real.exp (2 * β) * b^L.val * A * (f s).re := by
  have he : ‖z * Complex.I‖ = radius L := by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_I, mul_one, hz]
  have ht := hf.iterate_le hβ h (he.trans_le (radius_le _)) hg L.val s
  rw [he, mul_pow, expense] at ht
  exact ht

theorem Weight.generator (hf : Weight β b f) (hβ : 0 ≤ β) (hE : (L.val : ℝ) * E ≤ B)
    (hF : IsCopy β b R p E F) (h : i ≠ j) (v : Carrier d)
    (hD : HasDerivAt (fun t => R (Casimir.rot h t) v) (D v) 0) (hv : Below f A (F v)) :
    Below f (Real.exp (2 * β + B) * Real.sqrt L.val * A) (F (D v)) := by
  intro s
  have hu := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (radius_pos L)
    (entire hβ (turn h) (F v) s).diffContOnCl (hf.boundary hβ h hv s)
  rw [deriv_norm hβ hf.value hF h v hD, mul_pow, ← Real.exp_natCast_mul,
    radius, one_div, div_inv_eq_mul] at hu
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  have h0 := hf.value
  have hs : Real.exp (-B) ≤ Real.exp (L.val * (-E)) := by
    rw [mul_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hE)
  apply le_of_mul_le_mul_left _ (show 0 < b^L.val * Real.exp (-B) * L.val by positivity)
  rw [mul_assoc _ (L.val : ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity)).trans (hu.trans_eq ?_)
  rw [Real.exp_add, Real.exp_neg]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end

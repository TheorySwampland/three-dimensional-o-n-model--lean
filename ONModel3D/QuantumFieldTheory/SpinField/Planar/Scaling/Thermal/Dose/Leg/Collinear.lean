module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Color

/-! The two collinear one-leg readings in the radial space at
one recovered law. The sign is geometric and is independent of
the choice of spin component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x : Point 2} {i j k : Fin 3}

def signed {E : Type} [Neg E] (b : Bool) (x : E) : E := if b then x else -x

def pole (K : Kernel 2) (Δ : ℝ) (x : Point 2) : Magnetic K Δ :=
  state (magneticExtension K) Δ (fun _ : Fin 1 => 0) (fun _ => x)

theorem pole_word (hx : x ≠ 0) (hx' : radius x < 1) :
    pole K Δ x = vector (magneticExtension K) Δ (Layer.one x hx hx' 0) :=
  (vector_eq_state (magneticExtension K) Δ (Layer.one x hx hx' 0)).symm

theorem pole_real (hx : x ≠ 0) (hx' : radius x < 1) : pole K Δ x ∈ realSpan K Δ := by
  rw [pole_word hx hx']
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨⟨Layer.one x hx hx' 0,⟨⟨0,rfl⟩,?_⟩⟩,rfl⟩)
  change (∏ _ : Fin 1, Color.coeff ![true,false] 0) = 1
  norm_num [Color.coeff,direction]

theorem collinear (hx : x ≠ 0) (hx' : radius x < 1) (ht : UnitRadius t) (b : Bool) :
    0 < 1 - signed b (radius x ^ 2 * t) ∧ inversion x ≠ t • signed b x ∧
    radius (inversion x - t • signed b x) =
      (radius x)⁻¹ * (1 - signed b (radius x ^ 2 * t)) := by
  have hp := radius_pos hx
  have hl : 0 < 1 - signed b (radius x ^ 2 * t) := by
    have ha := mul_le_of_le_one_right (sq_nonneg (radius x)) ht.2
    have hb := mul_pos (sq_pos_of_pos hp) ht.1
    have hc : radius x ^ 2 < 1 := by nlinarith only [hp,hx']
    cases b <;> simp [signed] <;> linarith only [ha,hb,hc]
  let a := (radius x ^ 2)⁻¹ * (1 - signed b (radius x ^ 2 * t))
  have ha : 0 < a := mul_pos (by positivity) hl
  have he : inversion x - t • signed b x = a • x := by
    cases b <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,smul_neg,
      inversion,a,sub_neg_eq_add,← add_smul,← sub_smul] <;> congr 1 <;> field_simp
  refine ⟨hl,sub_ne_zero.mp ?_,?_⟩
  · rw [he]
    exact smul_ne_zero ha.ne' hx
  rw [he,radius_smul ha.le]
  unfold a
  field_simp

theorem Geometry.pair_read (h : Geometry K Δ) (hx : x ≠ 0) (hx' : radius x < 1)
    (ht : UnitRadius t) (b : Bool) :
    ⟪pole K Δ x,normalized (magneticExtension K) Δ Δ t (pole K Δ (signed b x))⟫_ℝ =
      (1 - signed b (radius x ^ 2 * t)) ^ (-(2 * Δ)) := by
  have hy : signed b x ≠ 0 := by cases b <;> simp [signed,hx]
  have hy' : radius (signed b x) < 1 := by cases b <;> simp [signed,radius_neg,hx']
  obtain ⟨hp,hn,hd⟩ := collinear hx hx' ht b
  let u := Layer.one x hx hx' 0
  let v := Layer.one (signed b x) hy hy' 0
  have hs : u.scale Δ = radius x ^ (2*Δ) := by
    change (∏ _ : Fin 1, radius x ^ (2*Δ)) = _
    rw [Fin.prod_univ_one]
  have hl : Fin.append u.label v.label = ![0,0] := by funext k; fin_cases k <;> rfl
  have he : Fin.append u.outer ((t • ·) ∘ v.point) = ![inversion x,t • signed b x] := by
    funext k
    fin_cases k <;> rfl
  rw [pole_word hx hx',pole_word hy hy']
  have hr := Layer.normalized_read h.conformal h.bounded v u ht
  rw [hs,show (v.length:ℝ) = 1 by exact Nat.cast_one,
    sub_self,zero_mul,Real.rpow_zero,one_mul] at hr
  refine hr.trans ?_
  erw [hl,he,h.pair 0 0 _ _ hn,ite_eq_left rfl]
  rw [interaction_radius,hd,Real.mul_rpow (inv_pos.mpr (radius_pos hx)).le hp.le,
    Real.inv_rpow (radius_pos hx).le,neg_mul,Real.rpow_neg (radius_pos hx).le,inv_inv,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (radius_pos hx) _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end

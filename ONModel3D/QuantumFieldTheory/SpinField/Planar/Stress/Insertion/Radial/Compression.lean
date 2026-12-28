module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Polar

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Compression by two different positive radii separates the two
components of the transverse form. Only one fixed total radius is needed
for the weak primary estimate. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

private theorem isolate {r A B N : ℝ} (hr : 0 < r) (hs : 0 < s) (hst : s < t)
    (h₁ : r * |t*A+s*B| ≤ N) (h₂ : r * |t*B+s*A| ≤ N) :
    |A| ≤ (r*(t-s))⁻¹ * N := by
  have ht := hs.trans hst
  have h := abs_sub (t*(t*A+s*B)) (s*(t*B+s*A))
  rw [show t*(t*A+s*B)-s*(t*B+s*A) = (t+s)*(t-s)*A by ring, abs_mul,
    abs_of_pos (mul_pos (add_pos ht hs) (sub_pos.mpr hst)), abs_mul t, abs_mul s,
    abs_of_pos ht, abs_of_pos hs] at h
  rw [le_inv_mul_iff₀ (mul_pos hr (sub_pos.mpr hst))]
  apply le_of_mul_le_mul_left _ (add_pos ht hs)
  linarith only [mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_left h₁ ht.le, mul_le_mul_of_nonneg_left h₂ hs.le]

structure Regular (t : ℝ) : Prop where
  radius : UnitRadius t
  factor : ∃ a b : ℝ, Deep a ∧ Deep b ∧ b < a ∧ a * b = t

theorem exists_regular : ∃ t : ℝ, Regular t := by
  have ha : Deep (Real.exp (-1)) := by
    refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩, ?_⟩
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    exact unit_one

  have hb : Deep (Real.exp (-2)) := by
    refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩, ?_⟩
    rw [← Real.exp_add]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩
  exact ⟨_, ha.1.mul hb.1, _, _, ha, hb, Real.exp_lt_exp.mpr (by norm_num),rfl⟩

theorem regular_pair (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : Raw,
      |⟪lift G Δ p, P₀ G Δ i (shrink Δ ht.radius q)⟫_ℝ| ≤
        C * ‖lift G Δ p‖ * ‖lift G Δ q‖ := by
  obtain ⟨a,b,ha,hb',hab,rfl⟩ := ht.factor
  obtain ⟨r,hr,he⟩ := hu.polar i
  refine ⟨(r*(a-b))⁻¹, inv_pos.mpr (mul_pos hr (sub_pos.mpr hab)),fun p q => ?_⟩
  have h₁ := he.scaled hc hb hr ha hb' p q
  have h₂ := he.scaled hc hb hr ha hb' q p
  rw [move_X hc ha.1 hb'.1] at h₁ h₂
  rw [mul_comm ‖lift G Δ q‖] at h₂
  rw [mul_assoc]
  exact isolate hr hb'.1.1 hab h₁ h₂

theorem P_controlled (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) :

    Controlled G Δ ((P₀ G Δ i).comp (shrink Δ ht.radius)) := by
  obtain ⟨C,hC,h⟩ := regular_pair hc hb hu ht i
  exact controlled_of_inner hC.le h

theorem K_controlled (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) :
    Controlled G Δ ((K₀ G Δ i).comp (shrink Δ ht.radius)) := by
  obtain ⟨C,hC,h⟩ := regular_pair hc hb hu ht i
  refine controlled_of_inner (mul_nonneg ht.radius.1.le hC.le) (fun p q => ?_)
  rw [LinearMap.comp_apply,move_K_one hc ht.radius,abs_mul,abs_of_pos ht.radius.1]
  exact (mul_le_mul_of_nonneg_left (h q p) ht.radius.1.le).trans_eq (by ring)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

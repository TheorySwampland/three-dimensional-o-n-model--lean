module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Gap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Abel

/-! Only a bounded number of previous radii can decrease. After
normalizing their directions from the new point, every two distinct
directions are more than one unit apart in the original norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset E} {x y z : E}

def direction (y x : E) := (dist y x)⁻¹ • (y-x)

def shrinking (S : Finset E) (y : E) := S.filter (fun x => dist y x < radius S x)

theorem direction_norm (h : y ≠ x) : ‖direction y x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm,inv_mul_cancel₀ (dist_ne_zero.mpr h)]

theorem direction_scale (h : y ≠ x) : dist y x • direction y x = y-x := by
  rw [direction,smul_smul,mul_inv_cancel₀ (dist_ne_zero.mpr h),one_smul]

private theorem side (hx : y ≠ x) (hz : y ≠ z) (h : dist y x ≤ dist y z)
    (h' : dist y z < dist z x) : 1 < dist (direction y x) (direction y z) := by
  by_contra! hh
  rw [dist_eq_norm] at hh
  have he : z-x = dist y x • (direction y x - direction y z) +
      (dist y x - dist y z) • direction y z := by
    rw [smul_sub,sub_smul,direction_scale hx,direction_scale hz]
    abel
  apply h'.not_ge
  rw [dist_eq_norm z x,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,direction_norm hz,Real.norm_of_nonneg dist_nonneg,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [mul_le_of_le_one_right (dist_nonneg (x := y) (y := x)) hh]

theorem separated (hy : y ∉ S) (hx : x ∈ shrinking S y) (hz : z ∈ shrinking S y)
    (hxz : x ≠ z) : 1 < dist (direction y x) (direction y z) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hz
  have h : y ≠ x := fun h => hy (h.symm ▸ h₁)
  have h' : y ≠ z := fun h => hy (h.symm ▸ h₃)
  rcases le_total (dist y x) (dist y z) with hl | hl
  · exact side h h' hl (h₄.trans_le (radius_le h₁ hxz))
  rw [dist_comm]
  exact side h' h hl (h₂.trans_le (radius_le h₃ hxz.symm))

theorem finite_overlap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ M : ℕ, ∀ S : Finset E, ∀ y ∉ S, (shrinking S y).card ≤ M := by
  obtain ⟨T,_,hT,ht⟩ := (isCompact_closedBall (0:E) 1).finite_cover_balls
    (by norm_num : (0:ℝ)<1/2)
  let : Fintype T := hT.fintype
  refine ⟨Fintype.card T,fun S y hy => ?_⟩
  have hh (x : ↥(shrinking S y)) :
      ∃ t : T, dist (direction y x.val) t.val < 1/2 := by
    have he : y ≠ x.val := fun he => hy (he.symm ▸ (Finset.mem_filter.mp x.property).1)
    have hv : direction y x.val ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,direction_norm he]
    obtain ⟨t,ht'⟩ := Set.mem_iUnion.mp (ht hv)
    obtain ⟨hm,hb⟩ := Set.mem_iUnion.mp ht'
    exact ⟨⟨t,hm⟩,hb⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro x z he
    by_contra hn
    have h₁ := hf x
    rw [he] at h₁
    have h₂ := hf z
    rw [dist_comm] at h₂
    exact (separated hy x.property z.property (fun h => hn (Subtype.ext h))).not_ge
      ((dist_triangle _ _ _).trans ((add_le_add h₁.le h₂.le).trans_eq (by norm_num)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

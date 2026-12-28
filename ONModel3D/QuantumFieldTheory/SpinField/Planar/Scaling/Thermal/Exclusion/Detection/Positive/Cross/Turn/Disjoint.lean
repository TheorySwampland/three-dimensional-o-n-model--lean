module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Line

/-! If the overlap of two images is nonzero, transport the positive
part in the original charge back by the inverse rotation. This part is
dominated by the original ground state, so it belongs to the same line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter
open scoped InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Order PositivePlane)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : Fiber} {A : Frame P l}
  {x y z w : P.E} {a b : Circle} {χ : P.Charge}

theorem Image.inner (h : Image A a x y) (k : Image A a z w) :
    ⟪y,w⟫_ℝ = ⟪x,z⟫_ℝ := by
  have he := congrArg (fun r : ℝ => r^2) (h.sub k).norm
  simp only [norm_sub_sq_real,h.norm,k.norm] at he
  linarith only [he]

theorem disjoint (hp : PositivePlane A) (ho : Order P χ)
    (hx : Image A a (P.ground χ) x) (hy : Image A a⁻¹ (P.ground χ) y)
    (hx' : P.project χ x = ⟪x,P.ground χ⟫_ℝ • P.ground χ)
    (hy' : P.project χ y = ⟪y,P.ground χ⟫_ℝ • P.ground χ)
    (hne : x ≠ P.ground χ) : ⟪x,P.ground χ⟫_ℝ = 0 := by
  by_contra hc
  let c := ⟪x,P.ground χ⟫_ℝ
  have hpos := hx.positive hp ho (P.pos χ)
  have hz := hy.positive hp ho (P.pos χ)
  have hc' : 0 ≤ c := (ho.dual _).mp hpos _ (P.pos χ)
  have hdom : P.ground χ - c • y ∈ P.positive := by
    apply (hx.reverse.sub (hy.smul c)).positive hp ho
    rw [← show P.project χ x = c • P.ground χ from hx']
    exact ho.complement _ hpos
  have hpart : c • y ∈ P.positive := by
    refine (ho.dual _).mpr fun z h => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg hc' ((ho.dual _).mp hz _ h)
  have hown := ho.portion hpart hdom (P.own χ)
  rw [map_smul] at hown
  have hline := (smul_right_injective _ hc hown).symm.trans hy'
  have hunit := hy.norm
  rw [hline,norm_smul,Real.norm_of_nonneg ((ho.dual _).mp hz _ (P.pos χ)),P.unit,mul_one] at hunit
  rw [hunit,one_smul] at hline
  rw [hline] at hy
  exact hne (hx.unique (by simpa only [inv_inv] using hy.reverse))

theorem different (hp : PositivePlane A) (ho : Order P χ)
    {F : Circle → P.E}
    (h : ∀ a, Image A a (P.ground χ) (F a))
    (he : ∀ a, P.project χ (F a) = ⟪F a,P.ground χ⟫_ℝ • P.ground χ)
    (hne : F a ≠ F b) : ⟪F a,F b⟫_ℝ = 0 := by
  let c := b⁻¹*a
  have hv : Image A b (F c) (F a) := by
    have hu := (h c).reverse.mul (h a)
    rwa [show a*c⁻¹ = b by unfold c; group] at hu
  rw [hv.inner (h b)]
  refine disjoint hp ho (h c) (h c⁻¹) (he c) (he c⁻¹) ?_
  exact fun e => hne ((show Image A b (P.ground χ) (F a) from e ▸ hv).unique (h b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end

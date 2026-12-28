module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Kelvin

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Inversion covariance of the mixed stress reading. The scale factors
come from the center and each of the exterior magnetic legs. -/

open Stress.Visible.Spin
open Real Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    {T : Family (Primary G Δ 3)} {i j : Fin 3} {n : ℕ} {z : Config 2 n}

open Stress.Geometry

variable {x : Point 2} {y : Config 2 n}

theorem polarize_lowest (T : Family (Primary G Δ 3)) (A : Tensor) :
    Lowest (polarize (values T) A) := by
  intro i f
  have he (a b) : ⟪(T a b).val,P₀ G Δ i f⟫_ℝ = 0 := (T a b).property.2 i f
  simp only [polarize,values,sum_inner,real_inner_smul_left,he,mul_zero,Finset.sum_const_zero]

theorem evaluate_inversion (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hn : ∀ a b, Neutral (T a b).val)
    (l : Fin n → Fin 2) (hxy : Function.Injective (Fin.cons x y))
    (hx : x ≠ 0) (hy : ∀ i, y i ≠ 0) (A : Tensor) :
    evaluate G Δ l (inversion x) (inversion ∘ y)
        (polarize (values T) (reflection x * A * (reflection x).transpose)) =
      (radius x ^ (2*(3:ℝ)) * ∏ i, radius (y i) ^ (2*Δ)) *
        evaluate G Δ l x y (polarize (values T) A) := by
  have hy' := (Fin.cons_injective_iff.mp hxy).2
  have hd (i) : y i ≠ x := fun e => (Fin.cons_injective_iff.mp hxy).1 ⟨i,e⟩
  obtain ⟨r,hr,hu,hm,hk⟩ := reflected_scale hx hd
  let s := r * radius x ^ 2
  let B := reflection x * A * (reflection x).transpose
  let z := inversion ∘ magnify r (x,y)
  have hs : 0 < s := mul_pos hr (sq_pos_of_pos (radius_pos hx))
  have hi : Function.Injective (Fin.cons (inversion x) (inversion ∘ y)) := by
    rw [← Fin.comp_cons]
    exact inv_injective.comp hxy
  have h₁ (i) : 1 < radius (magnify r (x,y) i) :=
    lt_trans (by norm_num) (hm i)
  have h₂ (i) : 1 < radius (magnify s (inversion x,inversion ∘ y) i) :=
    lt_trans (by norm_num) (hk i)
  have hz : Good z := (external l (magnify_injective (p := (x,y)) hr hy') h₁).good
  have he : inversion ∘ magnify s (inversion x,inversion ∘ y) =
      (fun i => ((reflection x).mulVec ∘ z) i + -(r⁻¹ • inversion x)) :=
    funext fun i => reflected_word hx (hy i) (hd i) hr
  have ht : Good (inversion ∘ magnify s (inversion x,inversion ∘ y)) :=
    (external l (magnify_injective (p := (inversion x,inversion ∘ y)) hs
      (inv_injective.comp hy')) h₂).good
  have hw (i) : radius (((reflection x).mulVec ∘ z) i) < 1/3 := by
    rw [Function.comp_apply,radius_reflected hx]
    change radius (inversion (magnify r (x,y) i)) < 1/3
    rw [inv_radius (exterior_ne h₁ i),← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (hm i)
  have he' := Multiple.Expansion.Window.lowest_translate hc (polarize_lowest T B)
    l (hz.spatial (reflection_orthogonal hx)) hw hu (he ▸ ht)
  have hF := carries_frame hc hb hT hn (reflection_orthogonal hx) l z hz A
  have hg : ⟪polarize (values T) B,
      state G Δ l (inversion ∘ magnify s (inversion x,inversion ∘ y))⟫_ℝ =
      ⟪polarize (values T) A,state G Δ l z⟫_ℝ := by
    rw [he,← he']
    exact hF
  have hr₁ := evaluate_formula hc hb (polarize_eigen T B) l
    (p := (inversion x,inversion ∘ y)) hi hs h₂
  have hr₂ := evaluate_formula hc hb (polarize_eigen T A) l (p := (x,y)) hxy hr h₁
  dsimp only at hr₁ hr₂
  rw [hg] at hr₁
  unfold s at hr₁
  rw [reflected_size hx hy hd hr,reflected_factor n Δ hx hr] at hr₁
  refine hr₁.trans ?_
  rw [hr₂]
  have ha := pow_ne_zero n (Real.rpow_pos_of_pos (radius_pos hx) (2*Δ)).ne'
  unfold z
  generalize (radius x ^ (2*Δ)) ^ n = c at ha ⊢
  field_simp

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

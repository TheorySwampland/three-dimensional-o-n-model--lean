module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Difference

/-! Injecting marked relative positions and summing the interpolation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {X Y Z : J → Finset Site}
  {D Q r R : ℕ} {a : J} {u : ℝ} {t : ℤ}

theorem rect_sq {V : Type} (S : J → Finset V) (F : (J → V) → ℝ) :
    rect S F ^ 2 = ∑ x ∈ Fintype.piFinset S, F x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem rect_nonneg {V : Type} (S : J → Finset V) (F : (J → V) → ℝ) :
    0 ≤ rect S F := Real.sqrt_nonneg _

theorem advance_rect {l : ℕ} (h : ∀ a x, x ∈ X a → slide (2*(l:ℤ)) x ∈ Y a)
    (F : (J → Site) → ℝ) : rect X (fun x => F (advance l x)) ≤ rect Y F := by
  refine Real.sqrt_le_sqrt (sum_le_sum_of_injOn (advance l) (advance_injective l).injOn
    ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact Fintype.mem_piFinset.mpr fun a => h a _ (Fintype.mem_piFinset.mp hx a)

/-- Keep the marked height, then the translated table determines both the original
table and the number of steps. -/
theorem line (hi : ∀ x ∈ X a, x 0 ∈ levels t u R)
    (h : ∀ l < D, ∀ a x, x ∈ X a → slide (2*(l:ℤ)) x ∈ Y a)
    (hu : 0 ≤ u) (F : (J → Site) → ℝ) :
    (∑ x ∈ Fintype.piFinset X, ∑ l ∈ range D, F (advance l x)^2) ≤
      u*R*rect Y F^2 := by
  let ψ : ((J → Site) × ℕ) → ℤ × (J → Site) :=
    fun z => (z.1 a 0,advance z.2 z.1)
  have hinj : Function.Injective ψ := by
    rintro ⟨x,l⟩ ⟨y,m⟩ e
    have h₁ : x a 0 = y a 0 := congrArg Prod.fst e
    have h₂ : advance l x = advance m y := congrArg Prod.snd e
    have h₃ : x a 0 + 2*(l:ℤ) = y a 0 + 2*(m:ℤ) := congrFun (congrFun h₂ a) 0
    obtain rfl : l = m := by omega
    exact Prod.ext (advance_injective _ h₂) rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_levels (R := R) (t := t) hu)
    (sq_nonneg (rect Y F)))
  have he : (#(levels t u R):ℝ) * rect Y F^2 =
      ∑ z ∈ levels t u R ×ˢ Fintype.piFinset Y, F z.2 ^ 2 := by
    simp only [rect_sq,sum_product,sum_const,nsmul_eq_mul]
  rw [he,← sum_product']
  refine sum_le_sum_of_injOn ψ hinj.injOn ?_ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro z hz
  obtain ⟨⟨x,l⟩,hx,rfl⟩ := mem_image.mp hz
  have hx' := Fintype.mem_piFinset.mp (mem_product.mp hx).1
  exact mem_product.mpr ⟨hi _ (hx' a),Fintype.mem_piFinset.mpr
    fun j => h l (mem_range.mp (mem_product.mp hx).2) j _ (hx' j)⟩

/-- The two square sums in (4) on shifted rectangles give an estimate with
precisely one factor for the number of marked heights. -/
theorem interpolate (hr : 1 ≤ r) (hd : Q*r^2 ≤ D)
    (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) (hu : 0 ≤ u)
    (hy : ∀ l ≤ D, ∀ a x, x ∈ X a → slide (2*(l:ℤ)) x ∈ Y a)
    (hz : ∀ l < D, ∀ a x, x ∈ X a → slide (2*(l:ℤ)) x ∈ Z a)
    (F : (J → Site) → ℝ) :
    (Q:ℝ)*rect X F^2 ≤ 8*(r:ℝ)^2*(u*R)*(rect Y F^2 + ((D:ℝ)^r*rect Z (diff r F))^2) := by
  have h (x : J → Site) := evaluate hr hd (fun n => F (advance n x))
  simp only [advance_zero,diff_value] at h
  have hs := sum_le_sum (s := Fintype.piFinset X) fun x _ => h x
  rw [← mul_sum,← rect_sq,← mul_sum,sum_add_distrib,← mul_sum] at hs
  refine hs.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (line (D := D+1) hi (fun l hl => hy l (Nat.le_of_lt_succ hl)) hu F)
    (mul_le_mul_of_nonneg_left (line hi hz hu (diff r F)) (by positivity))) (by positivity)) ?_)
  rw [show 2*r=r*2 by omega,pow_mul]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end

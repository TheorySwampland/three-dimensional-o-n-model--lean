module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Depth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Domain

/-! Average the simultaneous normal translations. The first coordinate before the
translation records the multiplicity, so there is a single factor of the interval width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Mirror
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {J : Type} {s : Finset (J → Site)} {I : Finset ℤ}

/-- The shifted table together with the old height of a specified slot recovers
the shift and all the original sites. -/
def liftBack (a : J) (u : ℕ × (J → Site)) : ℤ × (J → Site) :=
  (u.2 a 0,fun j => slide (-u.1) (u.2 j))

theorem liftBack_inj (a : J) : Function.Injective (liftBack a) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ he
  have h₁ : x a 0 = y a 0 := congrArg Prod.fst he
  have h₂ (j) : slide (-d) (x j) = slide (-e) (y j) := congrFun (congrArg Prod.snd he) j
  have h₃ : x a 0 + -(d:ℤ) = y a 0 + -(e:ℤ) := congrFun (h₂ a) 0
  have h₄ : d = e := by omega
  subst e
  refine Prod.ext rfl (funext fun j => ?_)
  have h := congrArg (slide d) (h₂ j)
  simpa only [slide_slide,neg_add_cancel,slide_zero] using h

theorem sum_back {X Y : Finset (J → Site)} {g : ℕ} (a : J) {f : (J → Site) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hi : ∀ x ∈ X, x a 0 ∈ I)
    (hk : ∀ x ∈ X, ∀ d < g, (fun j => slide (-d) (x j)) ∈ Y)
    (hm : ∀ x ∈ X, ∀ d < g, f x ≤ f (fun j => slide (-d) (x j))) :
    g * ∑ x ∈ X, f x ≤ #I * ∑ y ∈ Y, f y := by
  classical
  let Z := range g ×ˢ X
  have h₁ : (g:ℝ) * ∑ x ∈ X, f x = ∑ u ∈ Z, f u.2 := by
    simp only [Z,sum_product,sum_const,card_range,nsmul_eq_mul]
  have h₂ : (#I:ℝ) * ∑ x ∈ Y, f x = ∑ u ∈ I ×ˢ Y, f u.2 := by
    simp only [sum_product,sum_const,nsmul_eq_mul]
  rw [h₁,h₂]
  have he : Z.image (liftBack a) ⊆ I ×ˢ Y := by
    intro z hz
    obtain ⟨⟨d,x⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hx⟩ := mem_product.mp h
    exact mem_product.mpr ⟨hi x hx,hk x hx d (mem_range.mp hd)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he fun _ _ _ => hf _)
  rw [sum_image (liftBack_inj _).injOn]
  exact sum_le_sum fun u hu => hm u.2 (mem_product.mp hu).2 _ (mem_range.mp (mem_product.mp hu).1)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A s₀ w u : ℝ} {p t : ℤ} {R r k q : ℕ}

/-- The moment on a rectangular set is small if any one slot lies in a band. -/
theorem forecast_band (hν : IsReflectionPositiveState ν.toMeasure) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hw : w ≤ 1/8) (hR : 16 ≤ R)
    (hp : Possible (slab s₀ w R) A R r p) (h : r < lastOrder A R)
    (S : Fin k → Finset Site) (hs : ∀ j, S j ⊆ ahead (slab s₀ w R) A R r p)
    (hu : 0 ≤ u) (a : Fin k) (hm : ∀ x ∈ S a, x 0 ∈ levels t u R) :
    rect S (forecast i j ν R q p) ≤ Real.sqrt (u * (64 * (r:ℝ)^(A+1))) *
      rect (fun _ => front₀ p (depth A R r) R R) (forecast (k := k) i j ν R q p) := by
  have he := sum_back (g := depth A R r) (X := Fintype.piFinset S)
    (Y := Fintype.piFinset fun _ => front₀ p (depth A R r) R R)
    (f := fun x => forecast i j ν R q p x ^ 2) a (fun _ => sq_nonneg _)
    (fun x hx => hm _ (Fintype.mem_piFinset.mp hx a))
    (fun x hx _ hd => Fintype.mem_piFinset.mpr fun j =>
      ahead_front hA hr hw hR hp h (hs j (Fintype.mem_piFinset.mp hx j)) hd)
    (fun x _ d _ => pow_le_pow_left₀ (forecast_nonneg _)
      (forecast_back hν p (Nat.cast_nonneg d) hq x) _)
  have hd : (0:ℝ) < depth A R r := Nat.cast_pos.mpr (depth_one _ _ _)
  have ht : (#(levels t u R):ℝ) / depth A R r ≤ u * (64 * (r:ℝ)^(A+1)) := by
    refine (div_le_div_of_nonneg_right (card_levels hu) hd.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (depth_ratio hA hr) hu
  rw [rect,rect,← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_right ht
    (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

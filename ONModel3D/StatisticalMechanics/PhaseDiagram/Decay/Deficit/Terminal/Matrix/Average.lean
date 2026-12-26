module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Clip

/-! Translation averaging in a fourth Schatten norm. A single old height recovers
the common translation of all four entries of the trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset

variable {α β γ δ : Type} {g : ℕ} {I : Finset ℤ}

theorem average_le {X : Finset α} {Y : Finset β} (p : ℤ)
    (φ : Fin g → α → β) (hφ : ∀ d, Function.Injective (φ d))
    (a : α → ℤ) (b : β → ℤ) (he : ∀ d x, b (φ d x) = a x + p + d.val)
    {f : α → ℝ} {F : β → ℝ} (hf : ∀ y ∈ Y, 0 ≤ F y)
    (hi : ∀ x ∈ X, f x ≠ 0 → a x ∈ I)
    (hm : ∀ d x, x ∈ X → φ d x ∈ Y ∧ f x ≤ F (φ d x)) :
    (g:ℝ) * ∑ x ∈ X, f x ≤ #I * ∑ y ∈ Y, F y := by
  classical
  let U := X.filter fun x => f x ≠ 0
  let Z := (univ : Finset (Fin g)) ×ˢ U
  let W := I ×ˢ Y
  let ψ (z : Fin g × α) : ℤ × β := (a z.2,φ z.1 z.2)
  have hinj : Function.Injective ψ := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    have ha : a x = a y := congrArg Prod.fst h
    have h₁ : φ d x = φ e y := congrArg Prod.snd h
    have h₂ := congrArg b h₁
    rw [he,he,ha] at h₂
    have hd : d = e := Fin.ext (by omega)
    subst e
    exact Prod.ext rfl (hφ d h₁)
  have h₁ : (g:ℝ) * ∑ x ∈ X, f x = ∑ z ∈ Z, f z.2 := by
    have hu : ∑ x ∈ U, f x = ∑ x ∈ X, f x := sum_subset (filter_subset _ X)
      (fun x hx hn => by_contra fun h => hn (mem_filter.mpr ⟨hx,h⟩))
    simp only [Z,sum_product,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₂ : (#I:ℝ) * ∑ y ∈ Y, F y = ∑ z ∈ W, F z.2 := by
    simp only [W,sum_product,sum_const,nsmul_eq_mul]
  rw [h₁,h₂]
  refine sum_le_sum_of_injOn ψ hinj.injOn ?_ ?_ (fun y hy _ => hf _ (mem_product.mp hy).2)
  · intro y hy
    obtain ⟨⟨d,x⟩,hx,rfl⟩ := mem_image.mp hy
    have hx' := mem_filter.mp (mem_product.mp hx).2
    exact mem_product.mpr ⟨hi _ hx'.1 hx'.2,(hm d _ hx'.1).1⟩
  · exact fun z hz => (hm z.1 z.2 (mem_filter.mp (mem_product.mp hz).2).1).2

/-- One summand in the trace of the square of the Gram matrix. -/
def traceTerm (M : α → β → ℝ) (z : β × β × α × α) : ℝ :=
  (M z.2.2.1 z.1 * M z.2.2.1 z.2.1) * (M z.2.2.2 z.1 * M z.2.2.2 z.2.1)

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem sum_traceTerm [DecidableEq β] (M : α → β → ℝ) :
    Schatten.norm 4 (Matrix.of M) ^ 4 = ∑ z, traceTerm M z := by
  rw [Schatten.norm_four_pow]
  simp only [traceTerm,Fintype.sum_prod_type,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.of_apply,sq,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm


theorem fourth_average [DecidableEq β] [DecidableEq δ]
    (f : Fin g → α → γ) (hf : ∀ d, Function.Injective (f d))
    (l : Fin g → β → δ) (hl : ∀ d, Function.Injective (l d))
    (a : α → β → ℤ) (b : γ → δ → ℤ)
    (he : ∀ d x y, b (f d x) (l d y) = a x y + d.val)
    {M : α → β → ℝ} {N : γ → δ → ℝ} (hN : ∀ u v, 0 ≤ N u v)
    (hi : ∀ x y, M x y ≠ 0 → a x y ∈ I)
    (hm : ∀ d x y, |M x y| ≤ N (f d x) (l d y)) :
    (g:ℝ) * Schatten.norm 4 (Matrix.of M)^4 ≤
      #I * Schatten.norm 4 (Matrix.of N)^4 := by
  let φ (d : Fin g) (z : β × β × α × α) :=
    (l d z.1,l d z.2.1,f d z.2.2.1,f d z.2.2.2)
  have hφ (d : Fin g) : Function.Injective (φ d) :=
    (hl d).prodMap ((hl d).prodMap ((hf d).prodMap (hf d)))
  rw [sum_traceTerm,sum_traceTerm]
  refine average_le 0 φ hφ (fun z => a z.2.2.1 z.1) (fun z => b z.2.2.1 z.1)
    (fun d x => by simp only [φ,he,add_zero]) ?_ ?_ ?_
  · exact fun _ _ => mul_nonneg (mul_nonneg (hN _ _) (hN _ _)) (mul_nonneg (hN _ _) (hN _ _))
  · exact fun z _ hz => hi _ _ (fun h => hz (by simp [traceTerm,h]))
  · intro d z _
    refine ⟨mem_univ _,(le_abs_self _).trans ?_⟩
    simp only [traceTerm,φ,abs_mul]
    exact mul_le_mul (mul_le_mul (hm d _ _) (hm d _ _) (abs_nonneg _) (hN _ _))
      (mul_le_mul (hm d _ _) (hm d _ _) (abs_nonneg _) (hN _ _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (hN _ _) (hN _ _))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

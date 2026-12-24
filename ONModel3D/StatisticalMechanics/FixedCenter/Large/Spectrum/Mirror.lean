module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
public import Mathlib.Logic.Function.DependsOn

/-! Reflection positivity for a product of spheres. The mirror may fix some
sites, and the two halves may be joined by finitely many products of
features. Fixing the common spins leaves a positive exponential kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] {θ : T → T} {A : Set T}

section Split

variable (θ A)

/-- The sites on the mirror. -/
abbrev Fixed : Type := {t : T // θ t = t}

/-- The sites on one side, off the mirror. -/
abbrev Side : Type := {t : T // t ∈ A ∧ θ t ≠ t}

variable {θ A}

def place : Fixed θ ⊕ (Side θ A ⊕ Side θ A) → T
  | .inl t => t.val
  | .inr (.inl t) => t.val
  | .inr (.inr t) => θ t.val

omit [Fintype T] in
theorem place_bijective (hi : Function.Involutive θ) (hc : ∀ t, t ∈ A ∨ θ t ∈ A)
    (hf : ∀ t, t ∈ A → θ t ∈ A → θ t = t) : Function.Bijective (place (θ := θ) (A := A)) := by
  constructor
  · rintro (s | s | s) (t | t | t) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (t.property.2 ((congrArg θ h).symm.trans (s.property.trans h))).elim
    · exact (t.property.2 ((hi t.val).symm.trans ((congrArg θ h).symm.trans
        (s.property.trans h))).symm).elim
    · exact (s.property.2 ((congrArg θ h).trans (t.property.trans h.symm))).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · have h' : θ t.val = s.val := h.symm
      exact (t.property.2 (hf _ t.property.1 (h'.symm ▸ s.property.1))).elim
    · exact (s.property.2 ((hi s.val).symm.trans ((congrArg θ h).trans
        (t.property.trans h.symm))).symm).elim
    · have h' : θ s.val = t.val := h
      exact (s.property.2 (hf _ s.property.1 (h'.symm ▸ t.property.1))).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hi.injective h))
  · intro t
    by_cases h : θ t = t
    · exact ⟨.inl ⟨t,h⟩,rfl⟩
    · rcases hc t with ha | ha
      · exact ⟨.inr (.inl ⟨t,ha,h⟩),rfl⟩
      · exact ⟨.inr (.inr ⟨θ t,ha,fun h' => h (hi.injective h')⟩),hi t⟩

end Split

theorem mirror_nonneg {β : ℝ} (hβ : 0 ≤ β) (hi : Function.Involutive θ)
    (hc : ∀ t, t ∈ A ∨ θ t ∈ A) (hf : ∀ t, t ∈ A → θ t ∈ A → θ t = t)
    {I : Type*} [Fintype I] {a : I → (T → Spin N) → ℝ} (ha : ∀ i, Continuous (a i))
    (hd : ∀ i, DependsOn (a i) A) {G : (T → Spin N) → ℝ} (hg : Continuous G)
    (hG : DependsOn G A) :
    0 ≤ ∫ η, G η * G (η ∘ θ) * Real.exp (β * ∑ i, a i η * a i (η ∘ θ)) ∂spinProduct N T := by
  classical
  let S := Fixed θ
  let H := Side θ A
  let e : S ⊕ (H ⊕ H) ≃ T := Equiv.ofBijective place (place_bijective hi hc hf)
  let F (η : T → Spin N) := G η * G (η ∘ θ) * Real.exp (β * ∑ i, a i η * a i (η ∘ θ))
  let join (ζ : S → Spin N) (l r : H → Spin N) : T → Spin N :=
    Sum.elim ζ (Sum.elim l r) ∘ e.symm
  have he (x : S ⊕ (H ⊕ H)) (ζ : S → Spin N) (l r : H → Spin N) :
      join ζ l r (place x) = Sum.elim ζ (Sum.elim l r) x :=
    congrArg _ (e.symm_apply_apply x)
  have hj (ζ : S → Spin N) (l r : H → Spin N) : join ζ l r ∘ θ = join ζ r l := by
    funext t
    obtain ⟨x,rfl⟩ := e.surjective t
    change join ζ l r (θ (place x)) = join ζ r l (place x)
    rcases x with x | x | x
    · have h : θ (place (.inl x : S ⊕ (H ⊕ H))) = place (.inl x : S ⊕ (H ⊕ H)) := x.property
      rw [h,he,he]
      rfl
    · have h : θ (place (.inr (.inl x) : S ⊕ (H ⊕ H))) = place (.inr (.inr x) : S ⊕ (H ⊕ H)) := rfl
      rw [h,he,he]
      rfl
    · have h : θ (place (.inr (.inr x) : S ⊕ (H ⊕ H))) = place (.inr (.inl x) : S ⊕ (H ⊕ H)) :=
        hi x.val
      rw [h,he,he]
      rfl
  have hh (ζ : S → Spin N) (l r : H → Spin N) : ∀ t ∈ A, join ζ l r t = join ζ l l t := by
    intro t ht
    obtain ⟨x,rfl⟩ := e.surjective t
    change join ζ l r (place x) = join ζ l l (place x)
    rcases x with x | x | x
    · rw [he,he]
      rfl
    · rw [he,he]
      rfl
    · have h : place (.inr (.inr x) : S ⊕ (H ⊕ H)) = θ x.val := rfl
      exact (x.property.2 (hf _ x.property.1 (h ▸ ht))).elim
  have hq (ζ : S → Spin N) (l r : H → Spin N) : F (join ζ l r) =
      G (join ζ l l) * G (join ζ r r) *
        Real.exp (β * ∑ i, a i (join ζ l l) * a i (join ζ r r)) := by
    have h1 {f : (T → Spin N) → ℝ} (h : DependsOn f A) (x y : H → Spin N) :
        f (join ζ x y) = f (join ζ x x) := h (hh ζ x y)
    simp only [F,hj]
    rw [h1 hG l r,h1 hG r l]
    simp only [fun i => h1 (hd i) l r,fun i => h1 (hd i) r l]
  have hcj : Continuous fun z : (S → Spin N) × (H → Spin N) × (H → Spin N) =>
      join z.1 z.2.1 z.2.2 := by
    refine continuous_pi fun t => ?_
    obtain ⟨x,rfl⟩ := e.surjective t
    change Continuous fun z : (S → Spin N) × (H → Spin N) × (H → Spin N) =>
      join z.1 z.2.1 z.2.2 (place x)
    simp only [he]
    rcases x with x | x | x
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply x).comp (continuous_snd.comp continuous_snd)
  have hθ : Continuous fun η : T → Spin N => η ∘ θ := continuous_pi fun t => continuous_apply _
  have hF : Continuous F := (hg.mul (hg.comp hθ)).mul
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (ha i).mul ((ha i).comp hθ))).rexp
  let U := MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ (H ⊕ H) => Spin N)
  let V := MeasurableEquiv.sumPiEquivProdPi (fun _ : H ⊕ H => Spin N)
  have hu : MeasurePreserving U.symm ((spinProduct N S).prod (spinProduct N (H ⊕ H)))
      (spinProduct N (S ⊕ (H ⊕ H))) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : S ⊕ (H ⊕ H) => sphereLaw N)
  have hv : MeasurePreserving V.symm ((spinProduct N H).prod (spinProduct N H))
      (spinProduct N (H ⊕ H)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : H ⊕ H => sphereLaw N)
  let K (ξ : S ⊕ (H ⊕ H) → Spin N) := F (ξ ∘ e.symm)
  have hk : Continuous K := hF.comp (continuous_pi fun t => continuous_apply _)
  have hUc : Continuous U.symm := by
    refine continuous_pi fun x => ?_
    rcases x with x | x
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd
  have h1 : (∫ η, F η ∂spinProduct N T) = ∫ ξ, K ξ ∂spinProduct N (S ⊕ (H ⊕ H)) :=
    (integral_spinProduct_reindex (N := N) e.symm F).symm
  rw [h1,← hu.integral_comp' K]
  have hi1 : Integrable (fun z => K (U.symm z))
      ((spinProduct N S).prod (spinProduct N (H ⊕ H))) :=
    (hk.comp hUc).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_prod _ hi1]
  refine integral_nonneg fun ζ => ?_
  rw [Pi.zero_apply]
  let L (y : H ⊕ H → Spin N) := K (U.symm (ζ,y))
  have hl : Continuous L := (hk.comp hUc).comp (Continuous.prodMk_right ζ)
  have hVc : Continuous V.symm := by
    refine continuous_pi fun x => ?_
    rcases x with x | x
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd
  change 0 ≤ ∫ y, L y ∂spinProduct N (H ⊕ H)
  rw [← hv.integral_comp' L]
  have hi2 : Integrable (fun z => L (V.symm z)) ((spinProduct N H).prod (spinProduct N H)) :=
    (hl.comp hVc).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_prod _ hi2]
  have hc1 : Continuous fun l : H → Spin N => join ζ l l :=
    hcj.comp ((Continuous.prodMk_right ζ).comp (continuous_id.prodMk continuous_id))
  have hn := ReflectionKernel.integral_nonneg (spinProduct N H) hβ
    (fun i => ⟨fun l => a i (join ζ l l),(ha i).comp hc1⟩)
    ⟨fun l => G (join ζ l l),hg.comp hc1⟩
  refine hn.trans_eq (integral_congr_ae (.of_forall fun l => integral_congr_ae
    (.of_forall fun r => ?_)))
  have hx : L (V.symm (l,r)) = F (join ζ l r) := by
    refine congrArg F (funext fun t => ?_)
    change U.symm (ζ,V.symm (l,r)) (e.symm t) = Sum.elim ζ (Sum.elim l r) (e.symm t)
    rcases e.symm t with x | x | x <;> rfl
  exact (hx.trans (hq ζ l r)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end

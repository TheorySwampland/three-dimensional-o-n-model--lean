module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table

/-! The observed site as an additional slot: multiplying a table by the signal of the
site is a derivative in one more slot, up to the removed cumulants which contain the
site. The formal part of positive/companion.md (4) and positive/single.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [DecidableEq J]

/-- The slots without the observed site. -/
def base (F : Series (Option J) ℝ) : Series J ℝ := pull Function.Embedding.some F

/-- The slots together with the observed site. -/
def lift (F : Series (Option J) ℝ) : Series J ℝ := pull Function.Embedding.some (slot none F)

omit [DecidableEq J] in
theorem none_notMem (B : Finset J) : (none : Option J) ∉ B.map Function.Embedding.some := by simp

theorem lift_apply (F : Series (Option J) ℝ) (B : Finset J) :
    lift F B = F (insert none (B.map Function.Embedding.some)) :=
  slot_apply F (none_notMem B)

omit [DecidableEq J] in
theorem base_apply (F : Series (Option J) ℝ) (B : Finset J) :
    base F B = F (B.map Function.Embedding.some) := rfl

theorem base_mul (F G : Series (Option J) ℝ) : base (F * G) = base F * base G := pull_mul _ F G

theorem base_expo (F : Series (Option J) ℝ) : base (expo F) = expo (base F) := pull_expo _ F

omit [DecidableEq J] in
theorem base_neg (F : Series (Option J) ℝ) : base (-F) = -base F := rfl

theorem lift_mul (F G : Series (Option J) ℝ) :
    lift (F * G) = lift F * base G + base F * lift G := by
  ext B
  rw [lift_apply, mul_insert F G (none_notMem B)]
  rw [Series.add_apply, Series.add_apply]
  exact congrArg₂ (· + ·) (congrFun (pull_mul Function.Embedding.some (slot none F) G) B)
    (congrFun (pull_mul Function.Embedding.some F (slot none G)) B)

theorem lift_neg (F : Series (Option J) ℝ) : lift (-F) = -lift F := by
  ext B; simp only [lift_apply, Series.neg_apply]

theorem lift_expo (F : Series (Option J) ℝ) : lift (expo F) = lift F * expo (base F) := by
  ext B
  rw [lift_apply, expo_insert F (none_notMem B), ← base_expo]
  exact congrFun (pull_mul Function.Embedding.some (slot none F) (expo F)) B

theorem base_loga_expo (F : Series (Option J) ℝ) (h : F ∅ = 1) :
    expo (base (loga F)) = base F := by rw [← base_expo, expo_loga_unit h]

theorem expo_base_loga (F : Series (Option J) ℝ) :
    expo (-base (loga F)) = expo (-loga (base F)) := by
  ext B
  refine expo_congr fun A _ hA => ?_
  rw [Series.neg_apply, Series.neg_apply]
  exact congrArg Neg.neg (pull_loga Function.Embedding.some F hA)

/-- The joint cumulants with the observed site. -/
theorem lift_loga (F : Series (Option J) ℝ) (h : F ∅ = 1) :
    lift (loga F) = expo (-loga (base F)) * lift F := by
  have h1 := lift_expo (loga F)
  rw [expo_loga_unit h, base_loga_expo F h] at h1
  have h2 := expo_neg_mul (base (loga F))
  rw [expo_base_loga, base_loga_expo F h] at h2
  rw [h1]
  linear_combination (-lift (loga F)) * h2

variable (p : Finset J → Prop) [DecidablePred p] (p' : Finset (Option J) → Prop) [DecidablePred p']

/-- The derivative of a corrected table in the observed site. -/
theorem lift_corrected (h : ∀ B : Finset J, p' (B.map Function.Embedding.some) ↔ p B)
    (M N : Series (Option J) ℝ) : lift (corrected p' M N) =
      corrected p (base M) (lift N) - lift (cut p' (loga M)) * corrected p (base M) (base N) := by
  have h1 : base (expo (-cut p' (loga M))) = expo (-cut p (loga (base M))) := by
    rw [base_expo]
    ext B
    refine expo_congr fun A _ hA => ?_
    rw [base_apply, Series.neg_apply, Series.neg_apply]
    refine congrArg Neg.neg ?_
    simp only [cut, h]
    split_ifs
    · exact pull_loga Function.Embedding.some M hA
    · rfl
  rw [corrected, lift_mul, lift_expo, lift_neg, h1, ← base_expo, h1, corrected, corrected]
  ring

/-- The observed coefficient for a signal which is a multiple of a slot plus a drift. -/
theorem slope_split (M : Series (Option J) ℝ) (hM : M ∅ = 1) (Mv : Series J ℝ) (γ ρ ρ' : ℝ) :
    slope ρ (base M) (const γ * lift M + Mv) =
      const γ * (lift (loga M) - const ρ') + slope (ρ - γ * ρ') (base M) Mv := by
  have h1 := lift_loga M hM
  have h2 : expo (-loga (base M)) * base M = 1 := by
    have h3 := expo_neg_mul (base (loga M))
    rwa [expo_base_loga, base_loga_expo M hM] at h3
  rw [slope, slope, h1, map_sub, map_mul]
  linear_combination (-(const γ * const ρ')) * h2

/-- The noise of a corrected table is its derivative in the observed site, up to products with
the removed cumulants of high order and with the drifts. -/
theorem noise_split (h : ∀ B : Finset J, p' (B.map Function.Embedding.some) ↔ p B)
    (M N : Series (Option J) ℝ) (Mr Nv : Series J ℝ) (γ ρ : ℝ) :
    noiseTerm p ρ (base M) Mr (base N) (const γ * lift N + Nv) =
      const γ * lift (corrected p' M N) + corrected p (base M) Nv -
        (const ρ + cut p (slope ρ (base M) Mr) - const γ * lift (cut p' (loga M))) *
          corrected p (base M) (base N) := by
  have h1 := lift_corrected p p' h M N
  have h2 : corrected p (base M) (const γ * lift N + Nv) =
      const γ * corrected p (base M) (lift N) + corrected p (base M) Nv := by
    simp only [corrected]; ring
  rw [noiseTerm, h2, h1]
  ring

/-- The joint cumulants with the observed site which are removed for the other slots but not
together with the site. For the order three they are the fourth cumulants. -/
def topPart (κ : Series (Option J) ℝ) : Series J ℝ := fun B =>
  if p B ∧ ¬ p' (insert none (B.map Function.Embedding.some)) then lift κ B else 0

/-- The noise of a corrected table: the derivative in the observed site, the drift against the
table, and products with the drifts and the cumulants of the highest order. -/
theorem noise_form (h : ∀ B : Finset J, p' (B.map Function.Embedding.some) ↔ p B)
    (h' : ∀ B : Finset J, p' (insert none (B.map Function.Embedding.some)) → p B)
    (h0 : p ∅) (h1 : p' {none}) (M N : Series (Option J) ℝ) (hM : M ∅ = 1) (Mv Nv : Series J ℝ)
    (γ c : ℝ) :
    noiseTerm p (γ * lift M ∅ + c) (base M) (const γ * lift M + Mv) (base N)
        (const γ * lift N + Nv) =
      const γ * lift (corrected p' M N) + (corrected p (base M) Nv -
        const c * corrected p (base M) (base N)) -
          (cut p (slope c (base M) Mv) + const γ * topPart p p' (loga M)) *
            corrected p (base M) (base N) := by
  have h2 : lift (loga M) ∅ = lift M ∅ := by
    rw [lift_loga M hM, Series.mul_empty, expo_empty, one_mul]
  have h3 : cut p (lift (loga M) - const (lift M ∅)) + const (lift M ∅) -
      lift (cut p' (loga M)) = topPart p p' (loga M) := by
    ext B
    simp only [Series.sub_apply, Series.add_apply, cut, topPart, const_apply, lift_apply]
    rcases eq_or_ne B ∅ with rfl | hB
    · simp only [lift_apply] at h2
      simp [h0, h1]
    · by_cases h5 : p' (insert none (B.map Function.Embedding.some))
      · simp [hB, h5, h' B h5]
      · by_cases h6 : p B <;> simp [hB, h5, h6]
  rw [noise_split p p' h, slope_split M hM Mv γ (γ * lift M ∅ + c) (lift M ∅), ← h3]
  have h4 : γ * lift M ∅ + c - γ * lift M ∅ = c := by ring
  rw [h4]
  have h5 (F G : Series J ℝ) : cut p (F + G) = cut p F + cut p G := by
    ext B
    simp only [cut, Series.add_apply]
    split_ifs <;> simp
  have h6 (a : ℝ) (F : Series J ℝ) : cut p (const a * F) = const a * cut p F := by
    ext B
    rw [const_mul_apply]
    simp only [cut]
    split_ifs
    · exact const_mul_apply a F B
    · rw [mul_zero]
  rw [h5, h6, map_add, map_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end

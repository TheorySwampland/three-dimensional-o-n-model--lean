module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Place
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Result
/-! Bounds of separated tables by one factor for every label, twoplane/envelope.md (1).
A double label with a short separation is split into two ordinary ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {ρ σ : ℝ}

/-- The factor of a double label with separation `d` and auxiliary distance `r`, (3). -/
def assisted (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (d r : ℕ) : ℝ :=
  double i j ν (r / 64) * √(axial i j ν (d / 4)) / √(axial i j ν r)

/-- The positive or negative labels with doubles in `X` and single labels in `P`. -/
def doubled {I O : Type} (x : I → Site) (y : O → Site) (X : Finset I) (P : Finset O) :
    Multiset Site := X.val.map x + X.val.map x + P.val.map y

/-- The auxiliary distances and the recursion for separations above a fixed threshold. -/
theorem long_table (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν)
    (hρ : 0 ≤ ρ) (hσ : 2 * ρ ≤ σ) (n k : ℕ) :
    ∃ (M : ℕ) (C : ℝ) (s : ℕ → ℕ), 256 ≤ M ∧ k ≤ M ∧ 1 ≤ C ∧
      (∀ d, 64 * M ≤ d → 64 ≤ s d ∧ s d ≤ d / M ∧
        (((d / M : ℕ) : ℝ) / s d) ^ σ * axial i j ν (d / M) ≤ axial i j ν (s d) ∧
        assisted i j ν d (s d) ≤ C * envelope i j ν ρ d) ∧
      ∀ {I O : Type} [DecidableEq I] [DecidableEq O] (x : I → Site) (y : O → Site)
        (d : I → ℕ) (w : O → ℝ), (∀ k, 64 * M ≤ d k) →
        (∀ k l, k ≠ l → d k ≤ radius (x k - x l)) → (∀ k o, d k ≤ radius (y o - x k)) →
        (∀ o, 0 ≤ w o) → (∀ o k, √(axial i j ν (radius (y o - x k) / 2)) ≤ w o) →
        (∀ o o', o ≠ o' → axial i j ν (radius (y o - y o')) ≤ w o * w o') →
        ∀ (X Y : Finset I) (P Q : Finset O), Disjoint X Y → Disjoint P Q →
          X.card + Y.card + P.card + Q.card ≤ n →
          table i j ν (doubled x y X P) (doubled x y Y Q) ≤
            C * (∏ k ∈ X ∪ Y, assisted i j ν (d k) (s (d k))) * ∏ o ∈ P ∪ Q, w o := by
  obtain ⟨c,-,hs⟩ := select p q hρ hσ
  obtain ⟨m,hm⟩ := leg_weight.{0,0} n
  obtain ⟨K,hK⟩ := weighted (ρ := ρ) e q p m c
  obtain ⟨L,A,-,hA,hL⟩ := hm K
  obtain ⟨M,B,hM,hk,hB,hs⟩ := hs L k
  let s := fun d => if h : 64 * M ≤ d then (hs d h).choose else 0
  have hsp (d : ℕ) (h : 64 * M ≤ d) : Choice i j ν ρ c L B d (s d) ∧ s d ≤ d / M ∧
      (((d / M : ℕ) : ℝ) / s d) ^ σ * axial i j ν (d / M) ≤ axial i j ν (s d) := by
    simp only [s,h,dite_true]
    exact (hs d h).choose_spec
  let C := max 1 (max A ((128:ℝ) ^ ρ * B))
  have hC₁ : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : (128:ℝ) ^ ρ * B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,C,s,hM,hk,le_max_left _ _,fun d hd => ?_,?_⟩
  · obtain ⟨h,hu,hg⟩ := hsp d hd
    refine ⟨h.low,hu,hg,?_⟩
    have hr := p.pos (s d)
    have hE := p.envelope_pos (ρ := ρ) (by omega : 1 ≤ d)
    have hl := h.low
    have h₁ : double i j ν (s d / 64) ≤ (128:ℝ) ^ ρ * envelope i j ν ρ (s d) := by
      have hz : (0:ℝ) < (s d / 64 : ℕ) := by exact_mod_cast (by omega : 0 < s d / 64)
      refine (double_le_scale (ρ := ρ) (by omega) (Nat.div_le_self _ _)).trans
        (mul_le_mul_of_nonneg_right ?_ (p.envelope_pos (by omega)).le)
      refine Real.rpow_le_rpow (by positivity) ?_ hρ
      rw [div_le_iff₀ hz]
      exact_mod_cast (by omega : s d ≤ 128 * (s d / 64))
    rw [assisted,div_le_iff₀ (Real.sqrt_pos.mpr hr)]
    calc _ ≤ (128:ℝ) ^ ρ * envelope i j ν ρ (s d) * √(axial i j ν (d / 4)) :=
          mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)
      _ = (128:ℝ) ^ ρ * (envelope i j ν ρ (s d) * √(axial i j ν (d / 4))) := by ring
      _ ≤ (128:ℝ) ^ ρ * (B * envelope i j ν ρ d * √(axial i j ν (s d))) :=
          mul_le_mul_of_nonneg_left h.pay (by positivity)
      _ = (128:ℝ) ^ ρ * B * (envelope i j ν ρ d * √(axial i j ν (s d))) := by ring
      _ ≤ C * (envelope i j ν ρ d * √(axial i j ν (s d))) :=
          mul_le_mul_of_nonneg_right hC₂ (by positivity)
      _ = _ := by ring
  · intro I O _ _ x y d w hd hx hy hw hz hzz X Y P Q hX hP hn
    have hl : Placed i j ν ρ c L B x y d (fun k => s (d k)) w :=
      ⟨fun k => (hsp _ (hd k)).1,hx,hy,hw,hz,hzz⟩
    have h := hL I O _ _ _ _ _ (hK hl) X Y P Q hX hP hn
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,place] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ ?_) ?_)
    · refine Finset.prod_nonneg fun k _ => ?_
      exact div_nonneg (mul_nonneg (p.double_pos _).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · exact Finset.prod_nonneg fun o _ => hw o

/-- The labels of a set, split by a property. -/
theorem split_map {I A : Type*} [DecidableEq I] (x : I → A) (X : Finset I)
    (P : I → Prop) [DecidablePred P] :
    X.val.map x = (X.subtype P).val.map (fun k => x k.val) +
      (X.subtype fun k => ¬ P k).val.map fun k => x k.val := by
  have h (Q : I → Prop) [DecidablePred Q] :
      (X.subtype Q).val.map (fun k => x k.val) = (X.val.filter Q).map x := by
    have hh := congrArg (fun S : Finset I => S.val.map x) (Finset.subtype_map (s := X) Q)
    rw [Finset.map_val,Multiset.map_map] at hh
    exact hh
  rw [h,h,← Multiset.map_add,Multiset.filter_add_not]

/-- Bounds of separated tables, twoplane/envelope.md (1). A separation is at most the
distance to every other centre, or one. -/
theorem separated (e : Exchange i j ν) (q : Reflected i j ν) (p : Profile i j ν)
    (hρ : 0 ≤ ρ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ {I O : Type} [DecidableEq I] [DecidableEq O] (x : I → Site) (y : O → Site)
        (d : I → ℕ) (f : O → ℕ), (∀ k, 1 ≤ d k) →
        (∀ k l, k ≠ l → d k ≤ max 1 (radius (x k - x l))) →
        (∀ k o, d k ≤ max 1 (radius (y o - x k))) →
        (∀ o k, f o ≤ max 1 (radius (y o - x k))) →
        (∀ o o', o ≠ o' → f o ≤ max 1 (radius (y o - y o'))) →
        ∀ (X Y : Finset I) (P Q : Finset O), Disjoint X Y → Disjoint P Q →
          X.card + Y.card + P.card + Q.card ≤ n →
          table i j ν (doubled x y X P) (doubled x y Y Q) ≤
            C * (∏ k ∈ X ∪ Y, envelope i j ν ρ (d k)) * ∏ o ∈ P ∪ Q, √(axial i j ν (f o / 4)) := by
  obtain ⟨M,A,s,hM,-,hA,hs,hT⟩ := long_table e q p hρ (le_refl (2 * ρ)) (2 * n) 0
  let t := 64 * M
  have hb := p.double_pos 1
  let T := max A ((t:ℝ) ^ ρ / double i j ν 1)
  have hT₁ : 1 ≤ T := hA.trans (le_max_left _ _)
  refine ⟨A * T ^ n,by positivity,?_⟩
  intro I O _ _ x y d f hd hxx hyx hyx' hyy X Y P Q hX hP hn
  let J := {k // t ≤ d k}
  let S := {k // ¬ t ≤ d k}
  let y' : O ⊕ (S ⊕ S) → Site := Sum.elim y (Sum.elim (fun k => x k.val) fun k => x k.val)
  let w : O ⊕ (S ⊕ S) → ℝ := Sum.elim (fun o => √(axial i j ν (f o / 4))) fun _ => 1
  let sh := fun X : Finset I => X.subtype fun k => ¬ t ≤ d k
  let P' := P.disjSum ((sh X).disjSum (sh X))
  let Q' := Q.disjSum ((sh Y).disjSum (sh Y))
  have he (X : Finset I) (P : Finset O) : doubled x y X P =
      doubled (fun k : J => x k.val) y' (X.subtype fun k => t ≤ d k)
        (P.disjSum ((sh X).disjSum (sh X))) := by
    simp only [doubled,y',Finset.disjSum,Multiset.disjSum,Multiset.map_add,Multiset.map_map,
      Function.comp_def,Sum.elim_inl,Sum.elim_inr,sh]
    rw [split_map x X fun k => t ≤ d k]
    abel
  have g₁ (r : ℕ) : axial i j ν r ≤ 1 := p.le_one r
  have hroot (r : ℕ) : √(axial i j ν r) ≤ 1 := Real.sqrt_le_one.mpr (g₁ r)
  have hself (r : ℕ) : axial i j ν r ≤ √(axial i j ν r) := by
    apply Real.le_sqrt_of_sq_le
    exact pow_le_of_le_one (p.pos r).le (g₁ r) two_ne_zero
  have ht : 1 < t := by unfold t; omega
  have dX : Disjoint (X.subtype fun k => t ≤ d k) (Y.subtype fun k => t ≤ d k) :=
    Finset.disjoint_left.mpr fun k hk hk' => Finset.disjoint_left.mp hX
      (Finset.mem_subtype.mp hk) (Finset.mem_subtype.mp hk')
  have dP : Disjoint P' Q' := by
    refine Finset.disjoint_left.mpr ?_
    rintro (o | o | o) hk hk' <;> simp only [P',Q',Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,
      sh,Finset.mem_subtype] at hk hk'
    · exact Finset.disjoint_left.mp hP hk hk'
    all_goals exact Finset.disjoint_left.mp hX hk hk'
  have hc (X : Finset I) : (X.subtype fun k => t ≤ d k).card + (sh X).card = X.card := by
    have := congrArg Multiset.card (split_map x X fun k => t ≤ d k)
    simpa only [Multiset.card_add,Multiset.card_map,Finset.card_val] using this.symm
  have half (X : Finset I) : ∏ k ∈ X.subtype (fun k => t ≤ d k), assisted i j ν (d k) (s (d k)) ≤
      T ^ X.card * ∏ k ∈ X, envelope i j ν ρ (d k) := by
    rw [Finset.prod_subtype_eq_prod_filter (fun k => assisted i j ν (d k) (s (d k))),
      Finset.prod_filter,← Finset.prod_const,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · split
      · exact div_nonneg (mul_nonneg (p.double_pos _).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      · exact zero_le_one
    · have hE := (p.envelope_pos (ρ := ρ) (hd k)).le
      split
      · next hk => exact (hs _ hk).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
      · next hk =>
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A _) hE)
        rw [div_mul_eq_mul_div,one_le_div hb]
        refine (Profile.envelope_floor (hd k)).trans (mul_le_mul_of_nonneg_right ?_ hE)
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : d k ≤ t)) hρ
  have h := hT (fun k : J => x k.val) y' (fun k => d k.val) w (fun k => k.property)
    (fun k l hkl => by
      have := hxx k.val l.val fun h => hkl (Subtype.ext h)
      have := k.property
      omega)
    (fun k o => by
      have := k.property
      rcases o with o | o | o
      · have := hyx k.val o
        simp only [y',Sum.elim_inl]; omega
      all_goals
        have := hxx k.val o.val fun h => o.property (h ▸ k.property)
        rw [radius_comm] at this
        simp only [y',Sum.elim_inl,Sum.elim_inr]; omega)
    (fun o => by rcases o with o | o <;> simp only [w,Sum.elim_inl,Sum.elim_inr] <;> positivity)
    (fun o k => by
      rcases o with o | o
      · have := hyx' o k.val
        have := hyx k.val o
        have := k.property
        exact Real.sqrt_le_sqrt (p.anti (by simp only [y',Sum.elim_inl]; omega))
      · exact hroot _)
    (fun o o' hne => by
      have two (o o' : O) (h : o ≠ o') : axial i j ν (radius (y o - y o')) ≤
          √(axial i j ν (f o / 4)) * √(axial i j ν (f o' / 4)) := by
        have h₁ := hyy o o' h
        have h₂ := hyy o' o h.symm
        rw [radius_comm] at h₂
        rw [← Real.mul_self_sqrt (p.pos _).le]
        exact mul_le_mul (Real.sqrt_le_sqrt (p.anti (by omega)))
          (Real.sqrt_le_sqrt (p.anti (by omega))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have one (o : O) (k : S) : axial i j ν (radius (y o - x k.val)) ≤ √(axial i j ν (f o / 4)) := by
        have := hyx' o k.val
        exact (hself _).trans (Real.sqrt_le_sqrt (p.anti (by omega)))
      rcases o with o | o <;> rcases o' with o' | o'
      · exact two o o' fun h => hne (by rw [h])
      · rw [show w (.inr o') = 1 from rfl,mul_one]
        rcases o' with o' | o' <;> exact one o o'
      · rw [show w (.inr o) = 1 from rfl,one_mul,radius_comm]
        rcases o with o | o <;> exact one o' o
      · exact (g₁ _).trans_eq (one_mul (1:ℝ)).symm)
    (X.subtype _) (Y.subtype _) P' Q' dX dP (by
      have := hc X
      have := hc Y
      simp only [P',Q',Finset.card_disjSum]
      omega)
  rw [he X P,he Y Q]
  refine h.trans ?_
  have h₁ : ∏ o ∈ P' ∪ Q', w o = ∏ o ∈ P ∪ Q, √(axial i j ν (f o / 4)) := by
    rw [Finset.prod_union dP,Finset.prod_union hP]
    simp [w,P',Q',Finset.prod_disjSum]
  have h₂ : 0 ≤ ∏ o ∈ P ∪ Q, √(axial i j ν (f o / 4)) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have h₃ (X : Finset I) : 0 ≤ ∏ k ∈ X, envelope i j ν ρ (d k) :=
    Finset.prod_nonneg fun k _ => (p.envelope_pos (hd k)).le
  have hT₀ : 0 ≤ T := zero_le_one.trans hT₁
  rw [h₁]
  refine mul_le_mul_of_nonneg_right ?_ h₂
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [Finset.prod_union dX]
  refine (mul_le_mul (half X) (half Y) (Finset.prod_nonneg fun k _ => div_nonneg (mul_nonneg
    (p.double_pos _).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (h₃ X))).trans ?_
  rw [Finset.prod_union hX,mul_mul_mul_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT₁ (by omega))
    (mul_nonneg (h₃ X) (h₃ Y))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Binary

/-! The entropy cost of a group of site probes, conditional on any other observations.
The induction keeps the square gains on the full family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

variable {Ω κ ι T : Type} [TopologicalSpace Ω] [Fintype κ] [Fintype ι] [Fintype T]
  (ν E : Expectation Ω) {l : ℝ}

def channels [DecidableEq T] (D : T → Channel Ω Bool) : Channel Ω (T → Bool) where
  prob b x := ∏ t, (D t).prob (b t) x
  cont b := continuous_finsetProd _ fun t _ => (D t).cont (b t)
  pos b x := Finset.prod_pos fun t _ => (D t).pos (b t) x
  total x := by
    rw [← Fintype.prod_sum (fun t b => (D t).prob b x)]
    exact Finset.prod_eq_one (fun t _ => (D t).total x)
  ref b := ∏ t, (D t).ref (b t)
  ref_pos b := Finset.prod_pos fun t _ => (D t).ref_pos (b t)
  ref_sum := by
    rw [← Fintype.prod_sum (fun t b => (D t).ref b)]
    exact Finset.prod_eq_one (fun t _ => (D t).ref_sum)

private def ProductEntropy (T : Type) [Fintype T] : Prop :=
    ∀ (F : T → Ω → ℝ) (_ : ∀ t, Continuous (F t)) (_ : ∀ t x, |l * F t x| ≤ 1 / 2)
      (κ : Type) [Fintype κ] (C : Channel Ω κ) (B : Channel Ω ι) (e : κ ≃ (T → Bool)),
      (∀ i x, C.prob i x = ∏ t, chance (l * F t x) (e i t)) →
      (∀ i, C.ref i = ∏ t, chance (l * ν (F t)) (e i t)) →
      (C.tensor B).entropy E ≤ B.entropy E +
        2 * l ^ 2 * ∑ t, (C.tensor B).gain E (centered ν (F t))

private theorem product_entropy (T : Type) [Fintype T] :
    ProductEntropy (ι := ι) (l := l) ν E T := by
  refine Fintype.induction_empty_option (P := fun T => ProductEntropy (ι := ι) (l := l) ν E T)
    ?_ ?_ ?_ T
  · intro T U _ e ih
    let := Fintype.ofEquiv U e.symm
    intro F hF hl κ _ C B q hp hr
    have hp' (i : κ) (x : Ω) :
        C.prob i x = ∏ t, chance (l * F (e t) x) (q i (e t)) := by
      rw [hp]
      exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
    have hr' (i : κ) : C.ref i = ∏ t, chance (l * ν (F (e t))) (q i (e t)) := by
      rw [hr]
      exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
    refine (ih (fun t => F (e t)) (fun t => hF _) (fun t => hl _) κ C B
      (q.trans (e.symm.arrowCongr (Equiv.refl Bool))) hp' hr').trans_eq ?_
    rw [Fintype.sum_equiv e _ (fun t => (C.tensor B).gain E (centered ν (F t))) fun _ => rfl]
  ·
    intro F hF hl κ _ C B q hp hr
    let e := (q.trans (Equiv.ofUnique _ Unit)).prodCongr (Equiv.refl ι)
    have h : (C.tensor B).entropy E = ((Channel.trivial Ω).tensor B).entropy E := by
      apply Channel.entropy_equiv _ _ _ e
      · intro i
        funext x
        change C.prob i.1 x * B.prob i.2 x = 1 * B.prob i.2 x
        rw [hp, Fintype.prod_empty]
      · intro i
        change C.ref i.1 * B.ref i.2 = 1 * B.ref i.2
        rw [hr, Fintype.prod_empty]
    simp [h, Channel.trivial_tensor]
  · intro T _ ih
    classical
    intro F hF hl κ _ C B q hp hr
    let D := channels (fun t : T => column ν (hF (some t)) (hl (some t)))
    let A := column ν (hF none) (hl none)
    let e : κ × ι ≃ Bool × ((T → Bool) × ι) :=
      ((q.trans (Equiv.piOptionEquivProd (β := fun _ => Bool))).prodCongr
        (Equiv.refl ι)).trans (Equiv.prodAssoc _ _ _)
    have ep (i : κ × ι) : (C.tensor B).prob i = (A.tensor (D.tensor B)).prob (e i) := by
      funext x
      change C.prob i.1 x * B.prob i.2 x =
        chance (l * F none x) (q i.1 none) *
          ((∏ t, chance (l * F (some t) x) (q i.1 (some t))) * B.prob i.2 x)
      rw [hp, Fintype.prod_option, mul_assoc]
    have er (i : κ × ι) : (C.tensor B).ref i = (A.tensor (D.tensor B)).ref (e i) := by
      change C.ref i.1 * B.ref i.2 =
        chance (l * ν (F none)) (q i.1 none) *
          ((∏ t, chance (l * ν (F (some t))) (q i.1 (some t))) * B.ref i.2)
      rw [hr, Fintype.prod_option, mul_assoc]
    have h1 := ih (fun t => F (some t)) (fun t => hF _) (fun t => hl _) _ D B
      (Equiv.refl (T → Bool)) (fun _ _ => rfl) (fun _ => rfl)
    have h2 := tensor_column_entropy ν E (hF none) (hl none) (D.tensor B)
    have h3 (t : T) : (D.tensor B).gain E (centered ν (F (some t))) ≤
        (A.tensor (D.tensor B)).gain E (centered ν (F (some t))) := by
      rw [Channel.gain_comm A]
      exact Channel.gain_tensor_le _ _ _ (continuous_centered ν _ (hF _))
    rw [Channel.entropy_equiv _ _ _ e ep er, Fintype.sum_option]
    simp only [fun G => Channel.gain_equiv _ _ E G e ep]
    have h4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ => h3 t)
      (by positivity : 0 ≤ 2 * l ^ 2)
    change (A.tensor (D.tensor B)).entropy E ≤
      (D.tensor B).entropy E + 2 * l ^ 2 * (A.tensor (D.tensor B)).gain E
        (centered ν (F none)) at h2
    linarith

variable [DecidableEq T] {F : T → Ω → ℝ} (hF : ∀ t, Continuous (F t))
  (hl : ∀ t x, |l * F t x| ≤ 1 / 2)

def group : Channel Ω (T → Bool) := channels fun t => column ν (hF t) (hl t)

theorem group_entropy (B : Channel Ω ι) :
    ((group ν hF hl).tensor B).entropy E ≤ B.entropy E +
      2 * l ^ 2 * ∑ t, ((group ν hF hl).tensor B).gain E (centered ν (F t)) :=
  product_entropy (ι := ι) (l := l) ν E T F hF hl _ (group ν hF hl) B (Equiv.refl _) (fun _ _ => rfl)
    (fun _ => rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end

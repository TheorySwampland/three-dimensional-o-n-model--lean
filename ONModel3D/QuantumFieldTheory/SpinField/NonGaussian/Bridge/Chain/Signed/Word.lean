module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Legs
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Neutral

/-! A signed word fixes the sign of every ordinary leg and of every double mark. It is one nonnegative term of the mixed reading with the same number of legs, so its value and its loss are bounded by that reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Sector Projection
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype E]
  {g : Graph I E} {w q r : I → ℝ} {W : J → I → ℝ} {A B : List (I → ℝ)} {S U : Finset J}
  {C : ℝ} {a : ℕ}

/-- The marks in S range over their windows, with double positive charge on U and double
negative charge elsewhere. Each window in A carries a positive and each window in B a negative
ordinary leg. -/
def word (g : Graph I E) (A B : List (I → ℝ)) (W : J → I → ℝ) (S U : Finset J) (r : I → ℝ) :=
  Panel.average W S fun Y => signed g A B (Probe.doubled Y U) (Probe.doubled Y (S \ U)) r

omit [DecidableEq I] in
theorem average_mul (W : J → I → ℝ) (S : Finset J) (c : ℝ) (F : (J → I) → ℝ) :
    Panel.average W S (fun Y => c * F Y) = c * Panel.average W S F := by
  simp only [Panel.average,Finset.mul_sum,mul_left_comm c]

omit [DecidableEq I] in
theorem average_sub (W : J → I → ℝ) (S : Finset J) (F H : (J → I) → ℝ) :
    Panel.average W S (fun Y => F Y - H Y) = Panel.average W S F - Panel.average W S H := by
  simp only [Panel.average,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem average_sum {K : Type*} (T : Finset K) (W : J → I → ℝ) (S : Finset J)
    (F : K → (J → I) → ℝ) :
    Panel.average W S (fun Y => ∑ i ∈ T, F i Y) = ∑ i ∈ T, Panel.average W S (F i) := by
  simp only [Panel.average,Finset.mul_sum]
  exact Finset.sum_comm

theorem word_nonneg (hW : 0 ≤ W) (hA : ∀ f ∈ A, 0 ≤ f) (hB : ∀ f ∈ B, 0 ≤ f) (S U : Finset J)
    (r : I → ℝ) : 0 ≤ word g A B W S U r :=
  Panel.average_nonneg hW S fun _ => signed_nonneg hA hB ..

theorem word_mono (hW : 0 ≤ W) (hA : ∀ f ∈ A, 0 ≤ f) (hB : ∀ f ∈ B, 0 ≤ f) (S U : Finset J)
    (h : r ≤ q) : word g A B W S U r ≤ word g A B W S U q :=
  Panel.average_mono hW S fun _ => signed_mono hA hB _ _ h

theorem continuous_word (g : Graph I E) (A B : List (I → ℝ)) (W : J → I → ℝ) (S U : Finset J) :
    Continuous (word g A B W S U) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_signed ..)

/-- The mixed reading is an exact sum over all choices of signs. -/
theorem joint_words (g : Graph I E) (w : I → ℝ) (a : ℕ) (W : J → I → ℝ) (S : Finset J)
    (r : I → ℝ) :
    2^S.card * Probe.pairing a * Panel.mixed g w a W S r =
      ∑ U ∈ S.powerset, ∑ c ∈ Finset.range (2*a+1), ((2*a).choose c : ℝ) *
        word g (.replicate c w) (.replicate (2*a-c) w) W S U r := by
  simp only [word,Panel.mixed,← average_mul,← average_sum]
  refine congrArg (Panel.average W S) (funext fun Y => ?_)
  rw [Probe.mixed_signed,mul_right_comm,mul_div_cancel₀ _ (by positivity : (2:ℝ)^S.card ≠ 0),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun U _ => by
    rw [mul_comm,Probe.signed,tilted_signed]

theorem signed_zero (g : Graph I E) (A B : List (I → ℝ)) {p n : I → ℕ} (r : I → ℝ)
    (h : A.length + ∑ i, p i ≠ B.length + ∑ i, n i) : signed g A B p n r = 0 := by
  have he : signed g A B p n r = legs A fun _ => legs B fun _ => 0 := by
    refine legs_congr _ fun u hu => legs_congr _ fun v hv => ?_
    have hz := Occupation.unbalanced g (p := u+p) (n := v+n) (by
      simpa only [Pi.add_apply,Finset.sum_add_distrib,hu,hv] using h) r
    change tagged g r (u+p) (v+n) = 0 at hz
    rw [Sector.residual,hz,zero_div]
  rw [he]
  simp only [legs_zero]

omit [Fintype J] [DecidableEq J] in
theorem sum_doubled (Y : J → I) (U : Finset J) : ∑ i, Probe.doubled Y U i = 2 * U.card := by
  simp only [Probe.doubled,Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

/-- An odd number of ordinary legs is never neutral. -/
theorem word_odd (g : Graph I E) (W : J → I → ℝ) (S U : Finset J)
    (h : ¬ Even (A.length+B.length)) (r : I → ℝ) : word g A B W S U r = 0 := by
  have he (Y : J → I) : signed g A B (Probe.doubled Y U) (Probe.doubled Y (S \ U)) r = 0 :=
    signed_zero _ _ _ _ fun hh => h (by
      rw [sum_doubled,sum_doubled] at hh
      exact ⟨B.length + (S \ U).card - U.card,by omega⟩)
  simp [word,he,Panel.average]

private theorem windows_le (hW : 0 ≤ W) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hA : ∀ f ∈ A, 0 ≤ f ∧ f ≤ C • w) (hB : ∀ f ∈ B, 0 ≤ f ∧ f ≤ C • w)
    {G : (I → ℕ) → (I → ℕ) → ℝ} (hG : ∀ p n, 0 ≤ G p n) (S U : Finset J) :
    Panel.average W S (fun Y => legs A fun u => legs B fun v =>
        G (u+Probe.doubled Y U) (v+Probe.doubled Y (S \ U))) ≤
      C^(A.length+B.length) * Panel.average W S (fun Y => labelSum w A.length fun u =>
        labelSum w B.length fun v => G (u+Probe.doubled Y U) (v+Probe.doubled Y (S \ U))) := by
  rw [← average_mul]
  refine Panel.average_mono hW S fun Y => ?_
  refine (legs_le hC hw hA (fun u => legs_nonneg (fun f hf => (hB f hf).1) fun _ => hG _ _)
    fun u => legs_le hC hw hB (fun _ => hG _ _) fun _ => le_rfl).trans_eq ?_
  rw [labelSum_mul,pow_add,mul_assoc]

omit [Fintype J] [DecidableEq J] in
private theorem select (F : Finset J → ℕ → ℝ) (hF : ∀ T c, 0 ≤ F T c) (hU : U ⊆ S) {c : ℕ}
    (hc : c ≤ 2*a) :
    F U c ≤ ∑ T ∈ S.powerset, ∑ c ∈ Finset.range (2*a+1), ((2*a).choose c : ℝ) * F T c := by
  have hn (T : Finset J) (d : ℕ) : 0 ≤ ((2*a).choose d : ℝ) * F T d :=
    mul_nonneg (Nat.cast_nonneg _) (hF T d)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun T => ∑ c ∈ Finset.range (2*a+1), ((2*a).choose c : ℝ) * F T c)
    (fun T _ => Finset.sum_nonneg fun d _ => hn T d) (Finset.mem_powerset.mpr hU))
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => ((2*a).choose c : ℝ) * F U c)
    (fun d _ => hn U d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
  exact le_mul_of_one_le_left (hF U c) (by exact_mod_cast Nat.choose_pos hc)

/-- The loss of a word with windows below C w is at most a fixed multiple of the joint loss. -/
theorem word_loss_le (hW : 0 ≤ W) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hA : ∀ f ∈ A, 0 ≤ f ∧ f ≤ C • w) (hB : ∀ f ∈ B, 0 ≤ f ∧ f ≤ C • w)
    (he : A.length+B.length = 2*a) (hU : U ⊆ S) (h : r ≤ q) :
    word g A B W S U q - word g A B W S U r ≤ C^(2*a) * (2^S.card * Probe.pairing a) *
      (Panel.mixed g w a W S q - Panel.mixed g w a W S r) := by
  have hh := windows_le hW hC hw hA hB (G := fun p n => residual g q p n - residual g r p n)
    (fun p n => sub_nonneg.mpr (residual_mono g h p n)) S U
  simp only [legs_sub,average_sub,← legs_replicate] at hh
  refine hh.trans ?_
  rw [he,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC _)
  rw [mul_sub,joint_words,joint_words,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  have hr : ∀ c, ∀ f ∈ List.replicate c w, 0 ≤ f := fun c f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hw
  have hs := select (F := fun T c => word g (.replicate c w) (.replicate (2*a-c) w) W S T q -
    word g (.replicate c w) (.replicate (2*a-c) w) W S T r) (fun T c => sub_nonneg.mpr
      (word_mono hW (hr _) (hr _) _ _ h)) hU (show A.length ≤ 2*a by omega)
  rwa [show 2*a-A.length = B.length by omega] at hs

/-- The same multiple bounds the word itself. -/
theorem word_le (hW : 0 ≤ W) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hA : ∀ f ∈ A, 0 ≤ f ∧ f ≤ C • w) (hB : ∀ f ∈ B, 0 ≤ f ∧ f ≤ C • w)
    (he : A.length+B.length = 2*a) (hU : U ⊆ S) :
    word g A B W S U r ≤ C^(2*a) * (2^S.card * Probe.pairing a) * Panel.mixed g w a W S r := by
  have hh := windows_le hW hC hw hA hB (G := residual g r) (residual_nonneg g r) S U
  simp only [← legs_replicate] at hh
  refine hh.trans ?_
  rw [he,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC _)
  rw [joint_words]
  have hr : ∀ c, ∀ f ∈ List.replicate c w, 0 ≤ f := fun c f hf => by
    rw [List.eq_of_mem_replicate hf]; exact hw
  have hs := select (F := fun T c => word g (.replicate c w) (.replicate (2*a-c) w) W S T r)
    (fun T c => word_nonneg hW (hr _) (hr _) _ _ _) hU (show A.length ≤ 2*a by omega)
  rwa [show 2*a-A.length = B.length by omega] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end

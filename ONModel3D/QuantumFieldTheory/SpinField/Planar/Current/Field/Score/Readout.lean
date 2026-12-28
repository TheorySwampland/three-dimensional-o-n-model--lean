module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Mixed

@[expose] public section

/-! Transfer observables of the labelled field ends through the two
orientation constraints. The sums are taken over the actual markings,
including their normalization by the factorial at each vertex. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
  {n : E ⊕ V → ℕ} {k : V → ℕ} (b : V → Bool) (P : Stitch (At R n))

abbrev Directions (n : E ⊕ V → ℕ) := Half n → Bool

def weighted (k : V → ℕ) (b : V → Bool) (P : Stitch (At R n)) (f : Directions n → ℝ) :=
  ∑ e : Marks (At R n) P k, reward b e * 𝔼 s : (pin b e).Solution, f s.val

theorem weighted_nonneg (k : V → ℕ) {f : Directions n → ℝ} (hf : ∀ s, 0 ≤ f s) :
    0 ≤ weighted k b P f := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (reward_nonneg ..) (Finset.expect_nonneg fun _ _ => hf _)

theorem weighted_const (k : V → ℕ) (x : ℝ) :
    weighted k b P (fun _ => x) = ratio k b P * x := by
  rw [weighted,ratio_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases isEmpty_or_nonempty (pin b e).Solution with h|h
  · simp only [reward,pinned_count,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,zero_div]
  rw [Fintype.expect_const]

theorem weighted_sub (k : V → ℕ) (f g : Directions n → ℝ) :
    weighted k b P (fun s => f s - g s) = weighted k b P f - weighted k b P g := by
  simp only [weighted,Finset.expect_sub_distrib,mul_sub,Finset.sum_sub_distrib]

theorem weighted_sum (k : V → ℕ) {I : Type} [Fintype I] (f : I → Directions n → ℝ) :
    weighted k b P (fun s => ∑ i, f i s) = ∑ i, weighted k b P (f i) := by
  simp only [weighted,Finset.expect_sum_comm,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem weighted_linear (k : V → ℕ) (f : Directions n → ℝ) (x : ℝ) :
    weighted k b P (fun s => f s * x) = weighted k b P f * x := by
  simp only [weighted,← Finset.expect_mul,Finset.sum_mul,mul_assoc]

theorem sum_legal (e : Marks (At R n) P k) (f : Directions n → ℝ) :
    positions R n k b P e * (𝔼 s : (pin b e).Solution, f s.val) =
      ∑ a : Bits n, if legal (At R n) k (pointing R a) b P e then f (orient a) else 0 := by
  rw [pinned_count,Fintype.card_mul_expect,← Finset.sum_filter]
  refine ((pinned b e).sum_comp (fun s => f s.val)).symm.trans ?_
  exact (Finset.sum_subtype _ (fun _ => by simp) (fun a => f (orient a))).symm

theorem weighted_layer (k : V → ℕ) (f : Directions n → ℝ) :
    ∑ P : Stitch (At R n), weighted k b P f * intensity P =
      ∑ a : Bits n, if accepts R (fun x => source (k x) (b x)) a then f (orient a) else 0 := by
  let D := denominator (At R n) k
  have hd := denominator_pos (At R n) k
  have h₀ := denominator_pos (At R n) 0
  have h (P : Stitch (At R n)) (e : Marks (At R n) P k) :
      reward b e * (𝔼 s : (pin b e).Solution, f s.val) * intensity P =
        (∑ a : Bits n, (if legal (At R n) k (pointing R a) b P e then (1:ℝ) else 0) *
          f (orient a)) / D := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_legal b P]
    unfold D intensity reward
    have hp := dimension_pos P
    field_simp
  simp only [weighted,Finset.sum_mul,h,← Finset.sum_div]
  have hc (P : Stitch (At R n)) :
      (∑ e : Marks (At R n) P k, ∑ a : Bits n,
        (if legal (At R n) k (pointing R a) b P e then (1:ℝ) else 0) * f (orient a)) =
      ∑ a : Bits n, ∑ e : Marks (At R n) P k,
        (if legal (At R n) k (pointing R a) b P e then 1 else 0) * f (orient a) :=
    Finset.sum_comm
  simp_rw [hc]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.sum_mul,product_count,local_flux]
  unfold accepts
  split
  · exact mul_div_cancel_left₀ _ hd.ne'
  rw [zero_mul,zero_div]

def paired (k l : V → ℕ) (b c : V → Bool) (f : Directions n → Directions n → ℝ)
    (P Q : Stitch (At R n)) := weighted k b P (fun s => weighted l c Q (f s))

theorem two_layers (k l : V → ℕ) (b c : V → Bool) (f : Directions n → Directions n → ℝ)
    (A B : V → ℤ) (hk : A+B = fun x => source (k x) (b x))
    (hl : A-B = fun x => source (l x) (c x)) :
    (∑ t : Stitch (At R n) × Stitch (At R n),
      paired k l b c f t.1 t.2 * (intensity t.1 * intensity t.2)) =
      ∑ t : Bits n × Bits n,
        if accepts R (A+B) t.1 ∧ accepts R (A-B) t.2 then f (orient t.1) (orient t.2)
        else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,hk,hl]
  have ht (P : Stitch (At R n)) :
      (∑ Q : Stitch (At R n), paired k l b c f P Q * (intensity P * intensity Q)) =
        weighted k b P (fun s => ∑ Q : Stitch (At R n), weighted l c Q (f s) * intensity Q) *
        intensity P := by
    rw [weighted_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [weighted_linear,paired]
    ring
  simp_rw [ht,weighted_layer]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : accepts R (fun x => source (k x) (b x)) a <;> simp [h]

def value (s t : Directions n) :=
  ∑ a : End n, (sign (s (leaf a)):ℝ) * sign (t (leaf a))

omit [DecidableEq V] [Fintype E] in
theorem label_sum (u : Numbered V E) (c : Colour) :
    labels (readCounts c u) = ∑ x : V, count (readCounts c u) (.inr x) := by
  rw [labels,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,arm,count]

omit [DecidableEq V] [Fintype E] in
theorem end_total (a d : Bits n) :
    let u := number (E ⊕ V) ⟨n,a,d⟩
    red u + blue u = Fintype.card (End n) := by
  intro u
  simp only [red,blue,label_sum,← Nat.cast_add,← Finset.sum_add_distrib,readCounts_total,
    End,Fintype.card_sigma,Fintype.card_fin]
  rfl

omit [DecidableEq V] [Fintype E] in
theorem end_difference (a d : Bits n) :
    let u := number (E ⊕ V) ⟨n,a,d⟩
    red u - blue u = value (orient a) (orient d) := by
  intro u
  rw [red,blue,label_sum,label_sum,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib,
    value,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := congrArg (fun t : ℤ => (t:ℝ)) (sum_reading (u (.inr x)).2)
  simp only [Int.cast_sum,Int.cast_sub,Int.cast_natCast,reading,Int.cast_mul] at h
  refine h.symm.trans ?_
  simp only [orient,leaf,Bool.false_eq_true,ite_false,sign_not,Int.cast_neg,neg_mul,
    mul_neg,neg_neg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Conditional expectation of the two-colour reading under the
physical matching law. For signed readings the positive and negative
parts are summed separately, before passing to the matching law. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open MeasureTheory StatisticalMechanics PhaseDiagram XY
open XY.Current (integerCharge)
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
  {k l : V → ℕ} {b c : V → Bool} (A B : V → ℤ)
  (hk : A+B = fun x => source (k x) (b x))
  (hl : A-B = fun x => source (l x) (c x))

abbrev Observable := ℝ → ℝ → ℝ

def readout (k l : V → ℕ) (b c : V → Bool) (F : Observable) (ω : Draw R) :=
  paired k l b c (fun s t => F (Fintype.card (End ω.1)) (value s t)) ω.2.1 ω.2.2

def signal (R : Rotor V E) (A B : V → ℤ) (F : Observable) (u : Numbered V E) :=
  base R (integerCharge A) (integerCharge B) u * F (red u + blue u) (red u - blue u)

include hk hl in
theorem sample (F : Observable) (n : E ⊕ V → ℕ) :
    (∑ t : Stitch (At R n) × Stitch (At R n),
      readout k l b c F (R := R) ⟨n,t⟩ * density (R := R) ⟨n,t⟩) =
    ∑ t : Bits n × Bits n, signal R A B F (number (E ⊕ V) ⟨n,t⟩) := by
  let f (s t : Directions n) := F (Fintype.card (End n)) (value s t)
  have he := two_layers (R := R) k l b c f A B hk hl
  refine Eq.trans ?_ ((congrArg (Pair.Tape.weight R n * ·) he).trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact mul_left_comm _ _ _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [signal,end_total t.1 t.2,end_difference t.1 t.2,base,numbered,selected_iff]
  split
  · rfl
  rw [mul_zero,zero_mul]

include hk hl in
theorem readout_pos {F : Observable} (hf : ∀ M x, 0 ≤ F M x) {C : ℝ}
    (hs : HasSum (signal R A B F) C) :
    Integrable (readout k l b c F) (law R) ∧ (∫ ω, readout k l b c F ω ∂law R) = C := by
  have hp (ω : Draw R) : 0 ≤ readout k l b c F ω := by
    unfold readout paired
    apply weighted_nonneg
    intro s
    apply weighted_nonneg
    exact fun _ => hf _ _
  refine XY.Current.integral_of_weighted_sum singleton density_nonneg hp ?_
  apply hasSum_draw (fun ω => mul_nonneg (hp ω) (density_nonneg ω))
  apply ((number (E ⊕ V)).hasSum_iff.mpr hs).sigma
  intro n
  rw [sample A B hk hl F n]
  exact hasSum_fintype _

theorem readout_sub (k l : V → ℕ) (b c : V → Bool) (F G : Observable) (ω : Draw R) :
    readout k l b c (fun M x => F M x - G M x) ω =
      readout k l b c F ω - readout k l b c G ω := by
  simp only [readout,paired,weighted_sub]

include hk hl in
theorem readout_integral (F : Observable) {C : ℝ} (hs : HasSum (signal R A B F) C) :
    Integrable (readout k l b c F) (law R) ∧ (∫ ω, readout k l b c F ω ∂law R) = C := by
  let G : Observable := fun M x => |F M x|
  let H : Observable := fun M x => F M x + G M x
  have hg : Summable (signal R A B G) := by
    refine hs.summable.abs.congr fun u => ?_
    rw [signal,abs_mul,abs_of_nonneg (show 0 ≤ base R (integerCharge A) (integerCharge B) u
      from numbered_nonneg _ R.rate_nonneg _ _ _)]
    rfl
  have hh : HasSum (signal R A B H) (C + ∑' u, signal R A B G u) :=
    (hs.add hg.hasSum).congr_fun fun u => by simp only [signal,H,mul_add]
  obtain ⟨iG,eG⟩ := readout_pos A B hk hl (fun _ _ => abs_nonneg _) hg.hasSum
  obtain ⟨iH,eH⟩ := readout_pos A B hk hl
    (fun M x => by unfold H G; linarith only [neg_le_abs (F M x)]) hh
  have he : readout (R := R) k l b c F = fun ω =>
      readout k l b c H ω - readout k l b c G ω := by
    funext ω
    rw [← readout_sub]
    simp only [H,add_sub_cancel_right]
  rw [he,integral_sub iH iG,eH,eG,add_sub_cancel_right]
  exact ⟨iH.sub iG,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Cost

/-! The charge-pair weight of one whole table of copies is bounded
by a finite sum over the words it can contain. The factorial cost
of assigning labels cancels the change of bond multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Copy At copies copies_nonneg)
open Current.Field.Trail (full)
open Replica (offset removed labelled contribution baseWeight baseWeight_nonneg Ends)
open Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (i : V) (K : V → ℕ) (A B : V → ℤ) (m : E ⊕ V → ℕ)

def price := baseWeight R m / (denominator (At R m) K * choices R m K i)

theorem price_nonneg : 0 ≤ price R i K m :=
  div_nonneg (baseWeight_nonneg R m) (mul_pos (denominator_pos _ _) (choices_pos _ _ _ _)).le

def billed := price R i K m * (Fintype.card (Event R m K (A+B) i) : ℝ)

theorem billed_nonneg : 0 ≤ billed R i K A B m :=
  mul_nonneg (price_nonneg ..) (Nat.cast_nonneg _)

theorem billed_eq : billed R i K A B m = baseWeight R m * copies R m (A+B) *
    (reward R m K i / denominator (At R m) K) := by
  rw [billed,event_count,price]
  have hp := choices_pos R m K i
  have hd := denominator_pos (At R m) K
  field_simp

variable {k : ℕ}

def displaced (p : Path E k) :=
  if removed (List.ofFn p) ≤ m then
    labelled R i A B (List.ofFn p) (m - removed (List.ofFn p)) else 0

theorem labelled_nonneg (p : Path E k) : 0 ≤ labelled R i A B (List.ofFn p) m := by
  rw [← Replica.ticket_labelled]
  exact Replica.ticket_nonneg R i (Replica.amount_nonneg _ _ _ _) _ _ _ _

theorem displaced_nonneg (p : Path E k) : 0 ≤ displaced R i A B m p :=
  ite_nonneg (labelled_nonneg ..) le_rfl

omit [Fintype V] [Fintype E] in
theorem rest_eq (p : Path E k) : rest (bond p) m = m - removed (List.ofFn p) := by
  funext x
  rw [rest,Pi.sub_apply]
  exact congrArg (m x - ·) ((congrArg (@Fintype.card _) (Subsingleton.elim ..)).trans
    (removed_count p x))

theorem price_word (hc : A-B = positive K) (p : Path E k)
    (u : Assignment (bond p) m) :
    price R i K m * (Fintype.card (Assignment (bond p) m) *
      (if Ends R i (List.ofFn p) i then restCount R m K (A+B) p else 0)) =
      displaced R i A B m p := by
  have hu := recover_counts p u
  have hn : removed (List.ofFn p) ≤ m :=
    (le_add_of_nonneg_left (show 0 ≤ rest (bond p) m from fun _ => Nat.zero_le _)).trans_eq hu
  have ha : (Fintype.card (Assignment (bond p) m) : ℝ) =
      (∏ e, ((m e).factorial : ℝ)) / (∏ e, ((rest (bond p) m e).factorial : ℝ)) :=
    (congrArg (Nat.cast : ℕ → ℝ) (congrArg (@Fintype.card _) (Subsingleton.elim ..))).trans
      (assignment_card (enough u))
  rw [displaced,ite_eq_left hn,← rest_eq,ha]
  simp only [price,restCount,labelled,hu,hc,denominator,localFactor,visits_pos,
    Replica.denominator,choices]
  split <;> ring

theorem at_word (hc : A-B = positive K) (j : Fin (Fintype.card (Copy m)+1))
    (p : Path E j.val) :
    price R i K m * (∑ u : Assignment (bond p) m,
      (Fintype.card (Entry R m K (A+B) i ⟨j,p,u⟩) : ℝ)) ≤ displaced R i A B m p := by
  rcases isEmpty_or_nonempty (Assignment (bond p) m) with hu|⟨⟨u⟩⟩
  · rw [Finset.sum_of_isEmpty,mul_zero]
    exact displaced_nonneg ..
  refine le_trans ?_ (price_word R i K A B m hc p u).le
  refine mul_le_mul_of_nonneg_left ?_ (price_nonneg ..)
  refine (Finset.sum_le_card_nsmul _ _
    (if Ends R i (List.ofFn p) i then restCount R m K (A+B) p else 0) fun v _ =>
    entry_count R m K (A+B) i ⟨j,p,v⟩).trans_eq ?_
  rw [Finset.card_univ,nsmul_eq_mul]

def lengthBill (k : ℕ) := ∑ p : Path E k, displaced R i A B m p

theorem lengthBill_nonneg (k : ℕ) : 0 ≤ lengthBill R i A B m k :=
  Finset.sum_nonneg fun _ _ => displaced_nonneg ..

theorem billed_le (hc : A-B = positive K) :
    billed R i K A B m ≤
      ∑ j ∈ range (Fintype.card (Copy m)+1), lengthBill R i A B m j := by
  rw [billed,← Fintype.card_congr (Equiv.sigmaFiberEquiv (encode R m K (A+B) i)),
    Fintype.card_sigma,Nat.cast_sum,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_sigma,Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => at_word R i K A B m hc j p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! Reindex the original bond tables by subtracting the multiplicities
of the indicated word. This is injective at fixed word, and a single
finite enlargement suffices for every word of a prescribed length. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Copy At copies copies_nonneg)
open Current.Field.Trail (full)
open Replica (offset removed labelled contribution baseWeight baseWeight_nonneg Ends)
open Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (i : V) (K : V → ℕ) (A B : V → ℤ) (m : E ⊕ V → ℕ)

theorem fixed (h : B ≤ A) (F : Finset (E ⊕ V → ℕ)) (k : ℕ) :
    ∑ m ∈ F, lengthBill R i A B m k ≤ term R i k i 0 full (joint R A B) := by
  let G := F.biUnion fun m =>
    Finset.univ.image fun p : Path E k => m - removed (List.ofFn p)
  have hu : ∑ n ∈ G, contribution R i A B k n ≤ term R i k i 0 full (joint R A B) := by
    have hs := Replica.length_sum R i A B h k
    exact (hs.summable.sum_le_tsum _ (fun _ _ => Replica.contribution_nonneg ..)).trans_eq
      hs.tsum_eq
  refine le_trans ?_ hu
  simp only [lengthBill,Replica.contribution_labelled]
  rw [Finset.sum_comm,Finset.sum_comm (s := G)]
  refine Finset.sum_le_sum fun p _ => ?_
  let c := (removed (List.ofFn p) : E ⊕ V → ℕ)
  let D := F.filter (fun m => c ≤ m)
  have hi : Set.InjOn (fun m => m-c) (D : Set (E ⊕ V → ℕ)) := by
    intro a ha b hb he
    exact (tsub_add_cancel_of_le (mem_filter.mp ha).2).symm.trans
      ((congrArg (· + c) he).trans (tsub_add_cancel_of_le (mem_filter.mp hb).2))
  simp only [displaced,← Finset.sum_filter]
  rw [← Finset.sum_image (f := fun n => labelled R i A B (List.ofFn p) n) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => labelled_nonneg ..
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact mem_biUnion.mpr ⟨m,(mem_filter.mp hm).1,mem_image.mpr ⟨p,mem_univ _,rfl⟩⟩

theorem finite_bound (hc : A-B = positive K) (F : Finset (E ⊕ V → ℕ)) :
    ∑ m ∈ F, billed R i K A B m ≤ lift R i (joint R A B) i 0 full := by
  have h : B ≤ A := by
    rw [← sub_nonneg,hc]
    intro x
    change (0:ℤ) ≤ _
    simp [positive,Current.Field.Pair.source,XY.Current.Label.sign]
  let N := F.sup fun m => Fintype.card (Copy m)
  calc
    _ ≤ ∑ m ∈ F, ∑ k ∈ range (N+1), lengthBill R i A B m k := by
      refine Finset.sum_le_sum fun m hm => (billed_le R i K A B m hc).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ
        (le_sup (f := fun m => Fintype.card (Copy m)) hm))) fun _ _ _ => lengthBill_nonneg ..
    _ ≤ ∑ k ∈ range (N+1), term R i k i 0 full (joint R A B) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun _ _ => fixed R i A B h F _
    _ ≤ _ := (joint_summable R i A B i 0 full).sum_le_tsum _
      (fun _ _ => term_nonneg _ _ _ _ _ _ (joint_nonneg R A B))

theorem bills (hc : A-B = positive K) :
    Summable (billed R i K A B) ∧
    ∑' m, billed R i K A B m ≤ lift R i (joint R A B) i 0 full := by
  have hs := summable_of_sum_le (billed_nonneg R i K A B) (finite_bound R i K A B hc)
  exact ⟨hs,le_of_tendsto' hs.hasSum (finite_bound R i K A B hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

/-! For the two sampled matchings, the root has a spare slot or
a slot in a closed component avoiding every prescribed mark. Summing
this fraction against the two physical charges costs at most the
normalized return amplitude in the common environment. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching

open MeasureTheory StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (At Draw)
open Current.Field.Trail (full)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {R : Rotor V E} {m : E ⊕ V → ℕ} {P : Stitch (At R m)} {K : V → ℕ}

theorem leftover_nonneg (e : Marks (At R m) P K) (i : V) : 0 ≤ leftover e i := by
  unfold leftover
  positivity

theorem leftover_zero (e : Marks (At R m) P K) (i : V) (hi : K i = 0) :
    leftover e i = (1 + (Fintype.card (Slots e i) : ℝ) / 2) /
      ((Tape.degree (R := R) (n := m) i : ℝ) + 1) := by
  rw [leftover,hi,Nat.add_zero,Tape.degree]

variable (R m K) (i : V)

def remaining (P : Stitch (At R m)) :=
  ∑ e : Marks (At R m) P K, Tape.reward (fun _ => true) e * leftover e i

theorem remaining_nonneg (P : Stitch (At R m)) : 0 ≤ remaining R m K i P :=
  Finset.sum_nonneg fun e _ => mul_nonneg (Tape.reward_nonneg ..) (leftover_nonneg e i)

theorem remaining_sum :
    ∑ P : Stitch (At R m), remaining R m K i P * Tape.intensity P =
      reward R m K i / denominator (At R m) K := by
  rw [reward,Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [remaining,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hP := Tape.dimension_pos P
  have h0 := denominator_pos (At R m) 0
  have hK := denominator_pos (At R m) K
  rw [Tape.reward,Tape.intensity]
  field_simp

variable (A B : V → ℤ) (l : V → ℕ) (c : V → Bool)

theorem price_draw (hs : A+B = fun x => Current.Field.Pair.source (l x) (c x)) :
    (∑ t : Stitch (At R m) × Stitch (At R m),
      Tape.ratio l c t.1 * remaining R m K i t.2 * Tape.density (R := R) ⟨m,t⟩) =
      billed R i K A B m / R.Z 1 ^ 2 := by
  refine Eq.trans ?_ ((Tape.sum_two R m (Tape.marked l c)
    (fun P => remaining R m K i P * Tape.intensity P)).trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    change Tape.ratio l c t.1 * remaining R m K i t.2 *
      (Tape.weight R m * (Tape.intensity t.1 * Tape.intensity t.2)) = _
    rw [mul_left_comm,mul_mul_mul_comm (Tape.ratio ..),Tape.ratio_mul]
  · rw [Tape.marked_sum,remaining_sum,billed_eq,hs,← Replica.restore_one]
    have hp := R.Z_pos 1
    field_simp

theorem return_bound (hs : A+B = fun x => Current.Field.Pair.source (l x) (c x))
    (hc : A-B = positive K) (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    Integrable (fun ω : Draw R => Tape.ratio l c ω.2.1 *
      ∑ e : Marks (At R ω.1) ω.2.2 K, Tape.reward (fun _ => true) e * leftover e i)
        (Tape.law R) ∧
    (∫ ω : Draw R, Tape.ratio l c ω.2.1 *
      (∑ e : Marks (At R ω.1) ω.2.2 K, Tape.reward (fun _ => true) e * leftover e i)
        ∂Tape.law R) ≤ R.read (mark A) * R.read (mark B) * loop R i A B := by
  obtain ⟨hb,hle⟩ := bills R i K A B hc
  let F (ω : Draw R) := Tape.ratio l c ω.2.1 * remaining R ω.1 K i ω.2.2
  have hf (ω : Draw R) : 0 ≤ F ω :=
    mul_nonneg (Tape.ratio_nonneg ..) (remaining_nonneg ..)
  have ht : HasSum (fun ω : Draw R => F ω * Tape.density ω)
      ((∑' m, billed R i K A B m) / R.Z 1 ^ 2) := by
    apply Tape.hasSum_draw (fun ω => mul_nonneg (hf ω) (Tape.density_nonneg ω))
    exact (hb.hasSum.div_const _).congr_fun fun m => price_draw R m K i A B l c hs
  obtain ⟨hint,he⟩ := XY.Current.integral_of_weighted_sum Tape.singleton Tape.density_nonneg hf ht
  refine ⟨hint,he.le.trans ((div_le_div_of_nonneg_right hle (sq_nonneg _)).trans_eq ?_)⟩
  have hp := R.Z_pos 1
  rw [loop,unnormalized_one,unnormalized_one]
  field_simp

theorem arrival_le (hs : A+B = fun x => Current.Field.Pair.source (l x) (c x))
    (hc : A-B = positive K) (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    R.read (mark (A + unit i)) * R.read (mark (B - unit i)) + arrival R i A B ≤
    ∫ ω : Draw R, Tape.ratio l c ω.2.1 *
      (∑ e : Marks (At R ω.1) ω.2.2 K, Tape.reward (fun _ => true) e * (1 - leftover e i))
        ∂Tape.law R := by
  have h : B ≤ A := by
    rw [← sub_nonneg,hc]
    intro x
    change (0:ℤ) ≤ _
    simp [positive,Current.Field.Pair.source,XY.Current.Label.sign]
  have hp := Tape.paired_integral R A B l K c (fun _ => true) hs hc
  have ht := return_bound R K i A B l c hs hc hA hB
  calc
    _ = R.read (mark A) * R.read (mark B) -
        R.read (mark A) * R.read (mark B) * loop R i A B := by
      rw [arrival_eq _ _ _ _ hA hB,Opening.mass_eq _ _ _ _ h hA hB,upper,lower]
      field_simp
      ring
    _ ≤ _ := by
      refine (sub_le_sub hp.2.ge ht.2).trans_eq ?_
      rw [← integral_sub hp.1 ht.1]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Tape.ratio_sum ω.2.2 K (fun _ => true),mul_sub,mul_one,
        Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
end

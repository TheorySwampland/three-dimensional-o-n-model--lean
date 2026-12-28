module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact.Break
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Double

/-! Reduce the marks whose active field ends are paired by the
other matching to marks whose field ends are on different strands.
Only the latter have a direct sum-of-squares bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open MeasureTheory StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open Score (End leaf mate up active contact payment)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {k : V → ℕ}
  {P : Stitch (At R n)} (Q : Stitch (At R n))

variable [Fintype V] [Fintype E] [DecidableEq V]

def separateAt (e : Marks (At R n) P k) (a : End n) :=
  active (pin up e) a ∧ active (pin up e) (mate Q a) ∧
    (diagram P).piece (leaf a) ≠ (diagram P).piece (leaf (mate Q a))

def crossing (t : Marked R n k) :=
  ∑ a : End n, if separateAt Q t.2 a then (1:ℝ) else 0

theorem use_exchange (t : Marked R n k)
    (hk : ∀ i : LabelIndex k, k i.1 = 2) :
    reward up t.2 * contact (pin up t.2) Q ≤
      reward up t.2 * (crossing Q t + crossing Q (exchange t)) := by
  rcases isEmpty_or_nonempty (pin up t.2).Solution with he|hs₀
  · rw [Score.zero_reward,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (reward_nonneg ..)
  rw [crossing,crossing,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases he : active (pin up t.2) a ∧ active (pin up t.2) (mate Q a)
  · rw [ite_eq_left he]
    by_cases hs : (diagram t.1).piece (leaf a) = (diagram t.1).piece (leaf (mate Q a))
    · have ht : separateAt Q (exchange t).2 a :=
        separate t hs₀.some hk he.1 (Score.mate_ne Q a) hs
      rw [ite_eq_left ht]
      exact le_add_of_nonneg_left (ite_nonneg zero_le_one le_rfl)
    rw [ite_eq_left (show separateAt Q t.2 a from ⟨he.1,he.2,hs⟩)]
    exact le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)
  rw [ite_eq_right he]
  exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)

def paid (k : V → ℕ) (ω : Draw R) :=
  ∑ e : Marks (At R ω.1) ω.2.2 k, reward up e * crossing ω.2.1 ⟨ω.2.2,e⟩

theorem paid_nonneg (k : V → ℕ) (ω : Draw R) : 0 ≤ paid k ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (reward_nonneg ..)
    (Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)

theorem sum_cost (hk : ∀ i : LabelIndex k, k i.1 = 2) :
    (∑ P : Stitch (At R n), intensity P * payment (R := R) k ⟨n,Q,P⟩) ≤
      2 * ∑ P : Stitch (At R n), intensity P * paid (R := R) k ⟨n,Q,P⟩ := by
  have h :
      (∑ t : Marked R n k, intensity t.1 * (reward up t.2 * contact (pin up t.2) Q)) ≤
        2 * ∑ t : Marked R n k, intensity t.1 * reward up t.2 * crossing Q t := by
    refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (use_exchange Q t hk)
      (intensity_pos _).le).trans_eq ?_
    simp only [← mul_assoc,mul_add,Finset.sum_add_distrib,sum_exchange up (crossing Q),
      two_mul]
  simpa only [payment,paid,Finset.mul_sum,Fintype.sum_sigma,mul_assoc] using h

theorem sum_price (R : Rotor V E) (n : E ⊕ V → ℕ) (hk : ∀ i : LabelIndex k, k i.1 = 2) :
    (∑ u : Stitch (At R n) × Stitch (At R n),
      payment (R := R) k ⟨n,u⟩ * density (R := R) ⟨n,u⟩) ≤
      2 * ∑ u : Stitch (At R n) × Stitch (At R n),
        paid (R := R) k ⟨n,u⟩ * density (R := R) ⟨n,u⟩ := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ => ?_
  have ht := mul_le_mul_of_nonneg_left (sum_cost Q hk)
    (mul_nonneg (weight_nonneg R n) (intensity_pos Q).le)
  simp only [Finset.mul_sum] at ht ⊢
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_) <;> refine Finset.sum_congr rfl fun P _ => ?_
  · dsimp only [density]
    ring
  dsimp only [density]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end

/-! Integrate the local exchange comparison before applying the
sum-of-squares estimate. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact

open MeasureTheory StatisticalMechanics
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open Score (End up payment fields)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
  {k : V → ℕ}

theorem mass_formula {f : Draw R → ℝ} (hi : Integrable f (law R)) :
    HasSum (fun n : E ⊕ V → ℕ => ∑ t : Stitch (At R n) × Stitch (At R n),
      f ⟨n,t⟩ * density (R := R) ⟨n,t⟩) (∫ ω, f ω ∂law R) := by
  have hu : (⋃ a : Draw R, ({a} : Set _)) = Set.univ := by ext; simp
  have hd : Pairwise (fun a b : Draw R => Disjoint ({a} : Set _) {b}) :=
    fun _ _ h => Set.disjoint_singleton.mpr h
  have ht := hasSum_integral_iUnion (s := fun a : Draw R => ({a} : Set _))
    (fun _ => measurableSet_singleton _) hd hi.integrableOn
  rw [hu,setIntegral_univ] at ht
  have hs : HasSum (fun ω => f ω * density ω) (∫ ω, f ω ∂law R) :=
    ht.congr_fun fun ω => by
      rw [integral_singleton,measureReal_def,Pair.Tape.singleton,
        ENNReal.toReal_ofReal (density_nonneg _),smul_eq_mul,mul_comm]
  exact hs.sigma (fun _ => hasSum_fintype _)

theorem paid_le (ω : Draw R) : paid k ω ≤ payment k ω := by
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (reward_nonneg ..)
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · next h => exact le_of_eq (ite_eq_left ⟨h.1,h.2.1⟩).symm
  exact ite_nonneg zero_le_one le_rfl

theorem payment_le (ω : Draw R) (x : V) : payment (width (one x)) ω ≤ fields ω := by
  have ht : ratio (width (one x)) up ω.2.2 * fields ω ≤ fields ω := by
    rw [ratio_site]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((pattern _).site_le _)
  rw [ratio_sum,Finset.sum_mul] at ht
  refine le_trans ?_ ht
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (reward_nonneg ..)
  have he : fields ω = ∑ _a : End ω.1, (1:ℝ) := by simp [fields]
  rw [he]
  exact Finset.sum_le_sum fun _ _ => by split <;> norm_num

theorem payment_integrable (R : Rotor V E) (x : V) :
    Integrable (payment (width (one x))) (law R) := by
  refine (Score.fields_mean R).1.mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Score.payment_nonneg _ _)]
  exact payment_le _ _

theorem paid_integrable (R : Rotor V E) (x : V) :
    Integrable (paid (width (one x))) (law R) := by
  refine (payment_integrable R x).mono' (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (paid_nonneg _ _)]
  exact paid_le _

theorem mean_bound (R : Rotor V E) (x : V) :
    (∫ ω, payment (width (one x)) ω ∂law R) ≤
      2 * ∫ ω, paid (width (one x)) ω ∂law R := by
  have h₁ := mass_formula (payment_integrable R x)
  have h₂ := (mass_formula (paid_integrable R x)).mul_left 2
  refine hasSum_le (fun n => sum_price R n ?_) h₁ h₂
  intro i
  obtain ⟨j,a,rfl⟩ := which_all _ i
  exact two (one x) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact
end

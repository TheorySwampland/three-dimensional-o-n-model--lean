module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Convert the averaged bound into the pointwise reverse estimate,
charging failures only at the first mark. A mark outside the finite
graph has zero weight, so no lower bound on the volume is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Threshold Qualification Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {N j : ℕ} {ν : State} {V : Contact.Annulus} {L S r m ε U : ℝ}

private theorem outside_zero {x y : Site} (h : ¬ (x ∈ box N ∧ y ∈ box N)) :
    Contact.coupled ν V N j S L x y = 0 := by
  have hw (z : Site) (hz : z ∉ box N) (u : Contact.Leg N) :
      (Contact.marked ν N j z).value u = 0 := by
    simp [Contact.marked,Contact.markedWord,hz]
  unfold Contact.coupled Contact.Table.joint Contact.Table.jointRaw
  by_cases hx : x ∈ box N
  · simp [hw y (fun hy => h ⟨hx,hy⟩)]
  simp [hw x hx]

private noncomputable def debit (P : Cell N → ℝ≥0∞) (U : ℝ) (x : Site) :=
  if h : x ∈ box N then (P ⟨x,h⟩).toReal * U else 0

private theorem debit_nonneg {P : Cell N → ℝ≥0∞} (hU : 0 < U) (x : Site) :
    0 ≤ debit P U x := by
  unfold debit
  split <;> positivity

private theorem debit_sum (P : Cell N → ℝ≥0∞) (hν : IsFreeBoundaryState betaChi ν)
    (hU : 0 < U) (he : 0 < ε) (hP : ∀ x, P x ≠ ⊤)
    (hp : ∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j), P x ≤
      ENNReal.ofReal (ε / U * Contact.clock ν j)) :
    ∑ x ∈ Contact.region V j, debit P U x ≤ ε * Contact.clock ν j := by
  have hg := Contact.clock_pos hν j
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_sum (fun x _ => hP x)] at h
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h hU.le).trans_eq ?_)
  · rw [Finset.sum_mul]
    symm
    refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (fun _ hx => (Finset.mem_filter.mp hx).2) ?_ ?_
    · intro x hx hne
      have hx' : x ∉ box N := fun hn => hne ⟨⟨x,hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
      simp [debit,hx']
    exact fun x _ => by rw [debit,dite_eq_left x.property]
  rw [mul_right_comm,div_mul_cancel₀ _ hU.ne']

local notation "G" => freeGraph betaChi_pos.le (box N)

theorem reverse_of_mean (hν : IsFreeBoundaryState betaChi ν)
    (hU : 0 < U) (he : 0 < ε) (hLS : L ≤ S) (hl : L ≤ r)
    (hS : S ≤ V.a/2 * 2^j) (hd : 3*L/2 ≤ V.a/2 * 2^j)
    (ho : Contact.Occupation ν V U N j)
    (hp : ∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
        penalty ν V N j S L r m x ≤ ENNReal.ofReal (ε / U * Contact.clock ν j))
    (hc : ∀ x y : Cell N, dist y.val x.val < L/2 → x.val ∈ Contact.region V j →
      y.val ∈ Contact.region V j → mean ν V N j x.val y.val
        (common G (ball x.val L) (ball x.val S) (separated x.val r S m) x y) ≤
        ENNReal.ofReal (ε * amplitude ν (2^j)^2)) :
    Contact.Reverse ν V N j S L ε := by
  let P := penalty ν V N j S L r m
  have hn (x : Cell N) : P x ≠ ⊤ :=
    ne_of_lt ((penalty_le ν V (j := j) S L r m x).trans_lt
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
  refine ⟨debit P U,debit_nonneg hU,debit_sum P hν hU he hn hp,?_⟩
  intro x hx y hy hyx
  have ha := amplitude_pos hν (2^j)
  have hd' := debit_nonneg (P := P) hU x
  have hn' : 0 ≤ ε * amplitude ν (2^j)^2 + debit P U x * amplitude ν (2^j) := by positivity
  by_cases hi : x ∈ box N ∧ y ∈ box N
  · let a : Cell N := ⟨x,hi.1⟩
    let b : Cell N := ⟨y,hi.2⟩
    have hxy : dist a.val b.val + L ≤ V.a/2 * 2^j := by
      change dist x y + L ≤ _
      rw [dist_comm]
      linarith only [hd,hyx]
    apply (ENNReal.ofReal_le_ofReal_iff hn').mp
    refine (coupled_le ν (m := m) hLS hl hS hxy).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (hc a b hyx hx hy) ?_
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (ho b.val)) (P a)).trans_eq ?_
    rw [debit,dite_eq_left hi.1,mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hn _)]
  rw [outside_zero hi]
  exact hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

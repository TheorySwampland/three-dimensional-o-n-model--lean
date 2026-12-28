module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction

/-! The two ordinary chains from the weak labels to the observation
window. Each reading follows just one of the chains and uses the
response of the other on the remaining graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge
open Chain (see)
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I) (y v a b : I)

def attach (F : (I → ℝ) → ℝ) :=
  see G q y a fun r => F r * response G r v b

def coupled (F : (I → ℝ) → ℝ) :=
  ∑ i ∈ D, ∑ j ∈ D,
    (attach G q y v (P i) (P j) F + attach G q v y (P i) (P j) F)

theorem pair_split (hq : 0 ≤ q) :
    four G y v a b q =
      see G q y a (fun r => response G r v b) +
      see G q y b (fun r => response G r v a) := by
  rw [four, Chain.extract G hq]
  let W (z : I) := ∫ t, Sector.residual G (t 0) (Pi.single v 1)
    (Pi.single a 1 + Pi.single b 1 - Pi.single z 1) ∂Marked.law G q y z
  have h (u : I) : (∑ z, ((Pi.single u 1 : I → ℕ) z : ℝ) * W z) = W u := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _), Pi.single_eq_same,
      Nat.cast_one, one_mul]
    intro z _ hz
    rw [Pi.single_eq_of_ne hz, Nat.cast_zero, zero_mul]
  change ∑ z, (((Pi.single a 1 + Pi.single b 1 : I → ℕ) z) : ℝ) * W z = _
  simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [h a, h b]
  have ha : Pi.single a 1 + Pi.single b 1 - Pi.single a 1 = (Pi.single b 1 : I → ℕ) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Nat.add_sub_cancel_left]
  have hb : Pi.single a 1 + Pi.single b 1 - Pi.single b 1 = (Pi.single a 1 : I → ℕ) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Nat.add_sub_cancel]
  unfold W see
  rw [ha,hb]
  simp only [Sector.residual_single]

/-- There are two labelled choices even at coincident endpoints. -/
theorem coupled_one (hq : 0 ≤ q) (hu : q ≤ 1) :
    coupled G q D P y v (fun _ => 1) = pairs G q D P y v := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [attach, one_mul, pair_split G q y v _ _ hq]
  rw [Chain.switch G hq hu v (P i) y (P j)]

theorem diagonal_nonneg : 0 ≤ diagonal G q D P y v :=
  Finset.sum_nonneg fun _ _ => four_nonneg ..

theorem pairs_nonneg : 0 ≤ pairs G q D P y v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..

variable {q} {F U : (I → ℝ) → ℝ}

theorem attach_nonneg (hq : 0 ≤ q)
    (hf : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) : 0 ≤ attach G q y v a b F :=
  integral_nonneg_of_ae ((Marked.law_bound G y a hq).mono fun _ ht =>
    mul_nonneg (hf _ ht.1 ht.2) (response_nonneg ..))

theorem coupled_nonneg (hq : 0 ≤ q)
    (hf : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) : 0 ≤ coupled G q D P y v F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (attach_nonneg G _ _ _ _ hq hf) (attach_nonneg G _ _ _ _ hq hf)

theorem attach_mono (hq : 0 ≤ q) (hf : Continuous F) (hu : Continuous U)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ U r) :
    attach G q y v a b F ≤ attach G q y v a b U :=
  Chain.see_mono G hq y a (hf.mul (continuous_response ..)) (hu.mul (continuous_response ..))
    fun _ hr hq => mul_le_mul_of_nonneg_right (h _ hr hq) (response_nonneg ..)

theorem coupled_mono (hq : 0 ≤ q) (hf : Continuous F) (hu : Continuous U)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ U r) :
    coupled G q D P y v F ≤ coupled G q D P y v U :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    add_le_add (attach_mono G _ _ _ _ hq hf hu h) (attach_mono G _ _ _ _ hq hf hu h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

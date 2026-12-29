module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Compare the nonnegative half of the integer series to the translated power integral, then recover the negative half by reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open MeasureTheory Set

private theorem shifted_integral {t q : ℝ} (ht : 0 < t) (hq : 1 < q) :
    (∫ x : ℝ in Ioi 0, (x+t)^(-q)) = (q-1)⁻¹ * t^(1-q) := by
  have hs : (∫ x : ℝ in Ioi 0, (x+t)^(-q)) = ∫ x in Ioi t, x^(-q) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Ioi t).indicator (fun x : ℝ => x^(-q))) t]
    exact integral_congr_ae (.of_forall fun x => by
      simp only [indicator,mem_Ioi,lt_add_iff_pos_left])
  rw [hs,integral_Ioi_rpow_of_lt (by linarith) ht,
    show -q+1 = 1-q by ring,show 1-q = -(q-1) by ring,div_neg,neg_div,neg_neg,
    div_eq_inv_mul]

private theorem half {q t : ℝ} (hq : 1 < q) (ht : 1 ≤ t) :
    let f := fun n : ℕ => ((n:ℝ)+t)^(-q)
    Summable f ∧ (∑' n, f n) ≤ (1+(q-1)⁻¹) * t^(1-q) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let g := fun x : ℝ => (x + t)^(-q)
  have ha : AntitoneOn g (Ici 0) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos hx ht')
      (add_le_add_left hxy _) (by linarith)
  have hi : IntegrableOn g (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (neg_lt_zero.mpr ht')
  have hn (x) (hx : x ∈ Ioi (0:ℝ)) : 0 ≤ g x :=
    Real.rpow_nonneg (add_pos hx ht').le _
  refine ⟨ha.summable_of_integrableOn_Ioi_zero hi hn,(ha.tsum_le_integral hi hn).trans ?_⟩
  change (0+t)^(-q) + (∫ x : ℝ in Ioi 0, (x+t)^(-q)) ≤ _
  rw [zero_add,shifted_integral ht' hq,add_mul,one_mul]
  exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) _

theorem line_sum {q : ℝ} (hq : 1 < q) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, 1 ≤ t → Summable (fun j : ℤ => (t+‖j‖)^(-q)) ∧
      (∑' j : ℤ, (t+‖j‖)^(-q)) ≤ C * t^(1-q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨2 * (1+(q-1)⁻¹),by positivity,fun t ht => ?_⟩
  let f := fun j : ℤ => (t+‖j‖)^(-q)
  let g := fun n : ℕ => f n
  obtain ⟨hg,hle⟩ : Summable g ∧ (∑' n, g n) ≤ (1+(q-1)⁻¹) * t^(1-q) := by
    simpa only [g,f,Int.norm_natCast,add_comm t] using half hq ht
  have he (n : ℕ) : f (-(↑n+1)) = g (n+1) := by simp only [f,g,Nat.cast_add,Nat.cast_one,norm_neg]
  have hh : Summable fun n : ℕ => f (-(↑n+1)) := by
    simp_rw [he]
    exact (summable_nat_add_iff 1).mpr hg
  refine ⟨.of_nat_of_neg_add_one hg hh,?_⟩
  rw [tsum_of_nat_of_neg_add_one hg hh]
  refine (add_le_add hle (le_trans ?_ hle)).trans_eq (by ring)
  refine hh.tsum_le_tsum (fun n => ?_) hg
  rw [he]
  simp only [g,f,Int.norm_natCast]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right
    (Nat.cast_le.mpr (Nat.le_succ n)) _) (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

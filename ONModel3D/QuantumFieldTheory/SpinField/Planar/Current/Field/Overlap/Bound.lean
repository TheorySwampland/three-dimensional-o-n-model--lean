module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

/-! Neutral words of separated second harmonics in a weak homogeneous
field. The number of centres need not be limited by the exponent of
the susceptibility history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Table (loss factor enlargement)
open StatisticalMechanics.PhaseDiagram.Decay.Growth (table table_le_one)
open Critical (slidingConstant slidingConstant_pos)
open Charge.Tail (radius)

variable {ν : State} {δ A : ℝ} {m : ℕ}

def double {I V : Type} (x : I → V) (X : Finset I) : Multiset V :=
  X.val.map x + X.val.map x

def neutral (h : ℝ) (x : Fin m → Site) (X Y : Finset (Fin m)) :=
  table 0 1 (state h) (double x X) (double x Y)

theorem placement (m : ℕ) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ r : ℕ, ∀ g G B D : ℝ, ∀ x : Fin m → Site,
      Table.Layout h r g G B D L (Table.place x r) →
      ∀ X Y : Finset (Fin m), Disjoint X Y → X.card + Y.card = m → X.card = Y.card →
      neutral h x X Y ≤ C * (factor (G/g) * B)^m := by
  obtain ⟨L,C,hL,hC,hb⟩ := Table.weight_bound m
  refine ⟨L,C,hL,hC,fun h hh r g G B D x s X Y hd hc he => ?_⟩
  have ht := hb h hh r g G B D _ s X Y hd hc
  simpa [neutral,double,Table.balanced,he,Function.comp_def,Table.place] using ht

theorem inner_price (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ B ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ i : ℕ, i ≤ j → Real.sqrt (Charge.axial (state h) (2^i)) ≤ Four.price ν B i := by
  obtain ⟨a,B,ha,hB,hu⟩ := neutral_bound hν hδ hA hy
  have hc := slidingConstant_pos
  refine ⟨min 1 (a / Real.sqrt slidingConstant),max 1 (Real.sqrt B),by positivity,
    min_le_left ..,le_max_left ..,fun j h hh hm i hi => ?_⟩
  have ht := hu i h hh (inner_level hν ha (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) hi) (hm.trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))))
  refine (Real.sqrt_le_sqrt ht).trans ?_
  rw [Real.sqrt_mul hB.le]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)

theorem separated_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a : ℝ, 0 < a ∧ ∀ m k : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^(i+k))) →
      ∀ o : Site, ∀ F : Finset Site, Four.Fits F o (i+k) →
      ∀ x : Fin m → Site, (∀ a, x a ∈ F) → (∀ a b, a ≠ b → 2^i ≤ radius (x a - x b)) →
      ∀ X Y : Finset (Fin m), Disjoint X Y → X.card + Y.card = m → X.card = Y.card →
      neutral h x X Y ≤ K * amplitude ν (2^(i+k)) ^ m := by
  obtain ⟨a,B,ha,ha',hB,hu⟩ := inner_price hν hδ hA hy
  obtain ⟨c,hc,hc',hl⟩ := Table.inner_ordinary hν hδ hA hy
  obtain ⟨R,_,hr⟩ := Split.records hν hδ hA hy
  refine ⟨a,ha,fun m k => ?_⟩
  obtain ⟨L,C,hL,_,hb⟩ := placement m
  obtain ⟨n,hn,hn'⟩ := Table.choose_offset hc L k
  let S := factor (loss (n+k)/c) * (enlargement R c (n+k) * B)
  have hp := amplitude_pos hν (2^(n+k))
  let K := max (amplitude ν (2^(n+k)) ^ m)⁻¹ (C * S^m)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨K,hK,fun i h hh hm o F hf x hx hd X Y hX hY hXY => ?_⟩
  rcases le_total i n with hi|hi
  · have ht : amplitude ν (2^(n+k)) ≤ amplitude ν (2^(i+k)) :=
      Real.sqrt_le_sqrt (Charge.axial_antitone hν
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hi k)))
    refine (table_le_one (N := 2) (i := 0) (j := 1) (by decide) (state h) _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..)
      (pow_nonneg (amplitude_pos hν _).le _))
    rw [le_inv_mul_iff₀ (pow_pos hp m),mul_one]
    exact pow_le_pow_left₀ hp.le ht m
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hp' := Table.placed hν hh hc hc' hl hr hL hn hn' d
    (hm.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) ha')) hB (hu _ _ hh hm) hf x hx hd
  have ht := hb h hh _ _ _ _ _ x hp' X Y hX hY hXY
  let u := boxDensity ν (2^(d+n+k))
  have hw : 0 < u := boxDensity_pos hν (by positivity)
  change neutral h x X Y ≤
    C * (factor (loss (n+k) * u / (c * u)) *
      (enlargement R c (n+k) * Four.price ν B (d+n+k)))^m at ht
  rw [mul_div_mul_right _ _ hw.ne',Four.price,← mul_assoc (enlargement ..),
    ← mul_assoc (factor ..),mul_pow,← mul_assoc C] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (pow_nonneg (amplitude_pos hν _).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end

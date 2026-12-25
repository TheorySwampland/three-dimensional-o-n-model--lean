module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Part

/-! A centred neutral word times one ordinary window has a small reflected square,
arrival/hilbert.md (2). The neutral word and the remaining windows of the reflected square
are two neutral groups with mutual two-point functions of the order `√(b / D)`, so that the
exchange of labels, large-charge/labelexchange.md (1), and the infrared bound suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial MeasureTheory
open Duration (Window windowed two)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- arrival/hilbert.md (2), with `κ = 4` and `α = 1 / 64`. -/
theorem near (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Near i j ν := by
  have hN : 2 ≤ N.val := by
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 := Fin.val_ne_of_ne hij
    omega
  intro K₀
  set K := max K₀ 1 with hKd
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨A, hA0, hA⟩ := pair_le (ν := ν) h hij hN hK
  refine ⟨4, 4 * A + 8, 1 / 2 * (1 / 2) ^ 5, by norm_num, by positivity, by positivity, ?_⟩
  intro p b D d q hb hp hD hd hq hh hqs k up
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbD : 8 * b ≤ D := by
    have : (8 * b : ℝ) ≤ D := le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hD
    exact_mod_cast this
  have hD2 : 2 ≤ D := by omega
  set x := √(b:ℝ) with hxd
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x * x = b := Real.mul_self_sqrt (by linarith)
  have hx1 : x ≤ √(D:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show b ≤ D by omega))
  have hpow : ((b:ℝ) / D) ^ (1 / 2 * (1 / 2) ^ 5 : ℝ) = (x / √(D:ℝ)) ^ ((1 / 2 : ℝ) ^ 5) := by
    rw [Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
  rw [hpow]
  set E := (x / √(D:ℝ)) ^ ((1 / 2 : ℝ) ^ 5) with hE
  have hE0 : 0 ≤ E := by positivity
  have hbox : box b ⊆ box (D / 4) := box_mono (by omega)
  -- the windows in their natural units
  set P := x • p with hP
  set m : ℕ → Bool → Window := fun t s => x⁻¹ • part s (d t) with hm
  have hPl : IsLeg D (K * x) P := by
    refine ⟨smul_nonneg hx.le hp.nonneg, Finsupp.support_smul.trans (hp.support.trans hbox), ?_⟩
    rw [hP, Finsupp.sum_smul_index' (by simp)]
    simp only [smul_eq_mul]
    rw [← Finsupp.mul_sum, hp.total, mul_one]
    exact le_mul_of_one_le_left hx.le hK
  have hml (t) (ht : t < 2) (s) : IsLeg D (K * x) (m t s) := by
    refine ⟨smul_nonneg (inv_nonneg.mpr hx.le) (part_nonneg _ _), Finsupp.support_smul.trans
      ((part_support _ _).trans ((hd t ht).support.trans hbox)), ?_⟩
    rw [hm, Finsupp.sum_smul_index' (by simp)]
    simp only [smul_eq_mul]
    rw [← Finsupp.mul_sum]
    have h1 : ((part s (d t)).sum fun _ a => a) ≤ K * (x * x) := by
      rw [hx2]
      exact (part_total s (d t)).trans ((hd t ht).mass.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    calc _ ≤ x⁻¹ * (K * (x * x)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx.le)
      _ = _ := by field_simp
  have hPm (t) (ht : t < 2) (s) : two i j ν P (m t s) ≤ K := by
    have h1 : two i j ν P (m t s) = two i j ν p (part s (d t)) := by
      rw [hP, hm, two_smul_right, two_flip, two_smul_right, two_flip, ← mul_assoc,
        inv_mul_cancel₀ hx.ne', one_mul]
    rw [h1]
    exact (two_part_le h hij hp.nonneg s).trans ((hd t ht).response.trans (le_max_left _ _))
  have hw (t) (ht : t < 2) (s) : IsLeg D (K * x) (m t s) ∧ two i j ν P (m t s) ≤ K :=
    ⟨hml t ht s, hPm t ht s⟩
  have key := hA D x q P k up hD2 hx.le hx1 hq hh hqs hPl
  rw [← hE] at key
  have hAE : 0 ≤ A * E := by positivity
  have fin : 4 * (A * E) ≤ (4 * A + 8) * E := by linarith
  constructor
  · -- the word with one negative window
    have w1 : single p d (fun t => two i j ν p (d t)) 0 * leg q =
        centre i j ν q (legs {P} {m 0 true}) - centre i j ν q (legs {P} {m 0 false}) := by
      have e1 : legs {p} {d 0} = legs {P} {m 0 true} - legs {P} {m 0 false} := by
        simpa [legs] using anti_part hx.ne' p (d 0)
      rw [← map_sub, ← e1, centre_apply, single, mean_legs]
      simp [legs, two]
    have k1 (s s') := abs_le.mp (key 1 (by norm_num) {m 0 s} {m 0 s'} (by simp) (by simp)
      (by simpa using hw 0 (by norm_num) s) (by simpa using hw 0 (by norm_num) s'))
    simp only [Multiset.replicate_one] at k1
    refine le_trans ?_ fin
    have a1 := (k1 true true).2
    have a2 := (k1 true false).1
    have a3 := (k1 false true).1
    have a4 := (k1 false false).2
    rw [w1]
    simp only [← reflectedForm_apply, map_sub, LinearMap.sub_apply] at a1 a2 a3 a4 ⊢
    linarith
  · -- the word with two negative windows
    set W : Bool → Bool → Word := fun s s' =>
      centre i j ν q (legs (Multiset.replicate 2 P) {m 0 s, m 1 s'}) with hW
    have w2 : double p d (fun t => two i j ν p (d t)) (fun t u => defect i j ν p (d t) (d u)) 0 1 *
        leg q = C (1 / 2) * (W true true - W true false - W false true + W false false) := by
      have e1 : legs {p, p} {d 0, d 1} = legs (Multiset.replicate 2 P) {m 0 true, m 1 true} -
          legs (Multiset.replicate 2 P) {m 0 true, m 1 false} -
          legs (Multiset.replicate 2 P) {m 0 false, m 1 true} +
          legs (Multiset.replicate 2 P) {m 0 false, m 1 false} := by
        have h1 := anti_part hx.ne' p (d 0)
        have h2 := anti_part hx.ne' p (d 1)
        have h3 : legs {p, p} {d 0, d 1} = (leg p * anti (d 0)) * (leg p * anti (d 1)) := by
          simp only [legs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.prod_cons, Multiset.prod_singleton]
          ring
        have h4 (s s') : legs (Multiset.replicate 2 P) {m 0 s, m 1 s'} =
            (leg P * anti (m 0 s)) * (leg P * anti (m 1 s')) := by
          simp only [legs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_replicate,
            Multiset.prod_replicate]
          ring
        rw [h3, h1, h2, h4, h4, h4, h4]
        ring
      simp only [hW, ← map_sub, ← map_add]
      rw [← e1, centre_apply, double, mean_legs]
      have h5 : two i j ν p (d 0) * two i j ν p (d 1) - defect i j ν p (d 0) (d 1) =
          1 / 2 * windowed i j ν {p, p} {d 0, d 1} := by rw [defect]; ring
      rw [h5, C_mul]
      simp only [legs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
      ring
    have k2 (s s' t t') : |reflected i j ν k (height up D) (W s s') (W t t')| ≤ A * E :=
      key 2 le_rfl _ _ (by simp) (by simp)
        (by simpa using ⟨hw 0 (by norm_num) s, hw 1 (by norm_num) s'⟩)
        (by simpa using ⟨hw 0 (by norm_num) t, hw 1 (by norm_num) t'⟩)
    refine le_trans ?_ fin
    rw [w2, reflected_scale]
    have row (s s') : |reflected i j ν k (height up D) (W s s')
        (W true true - W true false - W false true + W false false)| ≤ 4 * (A * E) := by
      have a1 := abs_le.mp (k2 s s' true true)
      have a2 := abs_le.mp (k2 s s' true false)
      have a3 := abs_le.mp (k2 s s' false true)
      have a4 := abs_le.mp (k2 s s' false false)
      simp only [← reflectedForm_apply, map_sub, map_add] at a1 a2 a3 a4 ⊢
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have a1 := (abs_le.mp (row true true)).2
    have a2 := (abs_le.mp (row true false)).1
    have a3 := (abs_le.mp (row false true)).1
    have a4 := (abs_le.mp (row false false)).2
    set V := W true true - W true false - W false true + W false false
    have hV (F : Word) : reflected i j ν k (height up D) V F =
        reflected i j ν k (height up D) (W true true) F -
        reflected i j ν k (height up D) (W true false) F -
        reflected i j ν k (height up D) (W false true) F +
        reflected i j ν k (height up D) (W false false) F := by
      simp only [V, ← reflectedForm_apply, map_add, map_sub, LinearMap.add_apply,
        LinearMap.sub_apply]
    rw [hV]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end

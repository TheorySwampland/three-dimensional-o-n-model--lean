module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius

/-! One double label and two ordinary labels at distance at least `r` from it,
large-charge/tensorhardy.md, (8). Labels are moved along the axes through the
points at distance `r`, and orthogonal axes are joined by a diagonal plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory
open Threshold (BoundaryState)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem two_le_card (hij : i ≠ j) : 2 ≤ N.val := by
  have := Fin.val_ne_of_ne hij
  omega

theorem double_nonneg (r : ℕ) : 0 ≤ double i j ν r := Real.sqrt_nonneg _

section
variable (hij : i ≠ j) (h : BoundaryState β ν)
include hij h

omit hij in
theorem charge_le_coord (x : Site) (k : Fin 3) :
    charge i j 1 ν x ≤ axial i j ν (x k).natAbs := (Axis.reading_one h i j).le_coord x k

omit hij in
theorem charge_nonneg (x : Site) : 0 ≤ charge i j 1 ν x := (Axis.reading_one h i j).nonneg x

omit hij in
theorem axial_anti : Antitone (axial i j ν) := (Axis.reading_one h i j).antitone

omit hij in
theorem axial_nonneg (r : ℕ) : 0 ≤ axial i j ν r := charge_nonneg h _

theorem axial_pos {r : ℕ} (hr : 1 ≤ r) : 0 < axial i j ν r := by
  obtain ⟨c, hc, hl⟩ := Current.axial_lower (two_le_card hij) h i j
  exact lt_of_lt_of_le (by positivity) (hl r hr)

theorem double_anti : Antitone (double i j ν) := fun _ _ hr =>
  Real.sqrt_le_sqrt ((Axis.reading_two h hij).antitone hr)

theorem double_sq (r : ℕ) : double i j ν r ^ 2 = charge i j 2 ν (axis r) :=
  Real.sq_sqrt ((Axis.reading_two h hij).nonneg _)

/-- Bounds on the four pairings beyond a plane give a bound on the triple. -/
theorem triple_le_of (n : Normal) {m : ℕ} {u v : Site} {p q : ℝ} (hu : (m : ℤ) ≤ n.ht u)
    (hv : (m : ℤ) ≤ n.ht v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : charge i j 1 ν ((m - n.ht u) • n.v) ≤ p ^ 2)
    (h2 : charge i j 1 ν ((m - n.ht v) • n.v) ≤ q ^ 2)
    (h3 : charge i j 1 ν (n.mirror m v - u) * charge i j 1 ν (n.mirror m u - v) ≤
      p ^ 2 * q ^ 2) :
    Growth.triple i j ν 0 u v ≤ 2 * double i j ν m * (p * q) := by
  have hs := triple_sq_le hij h n (Int.natCast_nonneg m) hu hv
  have hb : charge i j 2 ν ((m : ℤ) • n.v) ≤ double i j ν m ^ 2 := by
    rw [double_sq hij h]
    exact (Axis.reading_two h hij).smul_le n le_rfl
  have hn := charge_nonneg (i := i) (j := j) h
  have hc := mul_le_mul h1 h2 (hn _) (sq_nonneg p)
  refine (abs_le_of_sq_le_sq' ?_ (by have := double_nonneg (i := i) (j := j) (ν := ν) m; positivity)).2
  calc _ ≤ _ := hs
    _ ≤ double i j ν m ^ 2 * (2 * (p ^ 2 * q ^ 2) + 2 * (p ^ 2 * q ^ 2)) :=
        mul_le_mul hb (by linarith only [hc, h3])
          (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (hn _) (hn _)))
            (mul_nonneg zero_le_two (mul_nonneg (hn _) (hn _)))) (sq_nonneg _)
    _ = _ := by ring

/-- Two labels beyond the coordinate plane at half the distance `r`. -/
theorem triple_axis {u v : Site} {k : Fin 3} {r : ℕ} (hu : (r : ℤ) ≤ u k) (hv : (r : ℤ) ≤ v k) :
    Growth.triple i j ν 0 u v ≤ 2 * double i j ν r *
      (√(axial i j ν (u k).natAbs) * √(axial i j ν (v k).natAbs)) := by
  have hg := axial_nonneg (i := i) (j := j) h
  have ha := axial_anti (i := i) (j := j) h
  have hht (x : Site) : (Normal.axis k).ht x = 2 * x k := Normal.axis_ht k x
  have hm (x y : Site) : ((Normal.axis k).mirror r x - y) k = r - x k - y k := by
    simp [Normal.mirror]
    ring
  refine triple_le_of hij h (Normal.axis k) (by rw [hht]; omega) (by rw [hht]; omega)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_ ?_
  · rw [Real.sq_sqrt (hg _), (Axis.reading_one h i j).smul_axis, hht]
    exact ha (by omega)
  · rw [Real.sq_sqrt (hg _), (Axis.reading_one h i j).smul_axis, hht]
    exact ha (by omega)
  · rw [Real.sq_sqrt (hg _), Real.sq_sqrt (hg _)]
    refine mul_le_mul ((charge_le_coord h _ k).trans (ha ?_))
      ((charge_le_coord h _ k).trans (ha ?_)) (charge_nonneg h _) (hg _)
    · rw [hm]; omega
    · rw [hm]; omega

/-- Two points on different half axes at distance `r`. -/
theorem triple_corner {k l : Fin 3} (hkl : k ≠ l) {r m : ℕ} (hm : 2 * m ≤ r) {e f : ℤ}
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    Growth.triple i j ν 0 (Pi.single k (e * r)) (Pi.single l (f * r)) ≤
      2 * double i j ν m * axial i j ν m := by
  have key {f : ℤ} (hf : f = 1 ∨ f = -1) :
      Growth.triple i j ν 0 (Pi.single k (r : ℤ)) (Pi.single l (f * r)) ≤
        2 * double i j ν m * axial i j ν m := by
    have hg := axial_nonneg (i := i) (j := j) h
    have ha := axial_anti (i := i) (j := j) h
    let n := Normal.diag k l hkl f hf
    have hff : f * f = 1 := by rcases hf with rfl | rfl <;> rfl
    have h1 : n.ht (Pi.single k (r : ℤ)) = r := by
      simp [n, Normal.diag_ht, Pi.single_eq_of_ne hkl.symm]
    have h2 : n.ht (Pi.single l (f * r)) = r := by
      simp [n, Normal.diag_ht, Pi.single_eq_of_ne hkl, ← mul_assoc, hff]
    have hv : n.v k = 1 := by simp [n, Normal.diag_v, Pi.single_eq_of_ne hkl]
    have hd : charge i j 1 ν (((m : ℤ) - r) • n.v) ≤ axial i j ν m := by
      refine (charge_le_coord h _ k).trans (ha ?_)
      rw [Pi.smul_apply, hv]
      simp only [smul_eq_mul, mul_one]
      omega
    have hs := triple_le_of hij h n (m := m) (p := √(axial i j ν m)) (q := √(axial i j ν m))
      (u := Pi.single k (r : ℤ)) (v := Pi.single l (f * r)) (by rw [h1]; omega)
      (by rw [h2]; omega) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [h1, Real.sq_sqrt (hg _)]; exact hd) (by rw [h2, Real.sq_sqrt (hg _)]; exact hd) (by
        rw [Real.sq_sqrt (hg _)]
        refine mul_le_mul ((charge_le_coord h _ k).trans (ha ?_))
          ((charge_le_coord h _ k).trans (ha ?_)) (charge_nonneg h _) (hg _)
        · simp only [Normal.mirror, h2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hv,
            Pi.single_eq_of_ne hkl, Pi.single_eq_same, smul_eq_mul]
          omega
        · simp only [Normal.mirror, h1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hv,
            Pi.single_eq_of_ne hkl, Pi.single_eq_same, smul_eq_mul]
          omega)
    rwa [Real.mul_self_sqrt (hg _)] at hs
  rcases he with rfl | rfl
  · simpa only [one_mul] using key hf
  · have hs := key (f := -f) (by rcases hf with rfl | rfl <;> simp)
    rw [← triple_neg h, ← Pi.single_neg, ← Pi.single_neg, neg_mul, neg_neg] at hs
    simpa only [neg_mul, one_mul] using hs

/-- Any two points on the half axes at distance `r`. -/
theorem triple_vertex {r m : ℕ} (hr : 1 ≤ r) (hm : 2 * m ≤ r) {c : ℝ} (hc : 1 ≤ c)
    (hg : axial i j ν m ≤ c * axial i j ν r) (k l : Fin 3) {e f : ℤ}
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
    Growth.triple i j ν 0 (Pi.single k (e * r)) (Pi.single l (f * r)) ≤
      8 * c * double i j ν m * axial i j ν r := by
  have hb := double_nonneg (i := i) (j := j) (ν := ν) m
  have hp := axial_pos hij h hr
  have hco {k l : Fin 3} (hkl : k ≠ l) {e f : ℤ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) :
      Growth.triple i j ν 0 (Pi.single k (e * r)) (Pi.single l (f * r)) ≤
        2 * c * double i j ν m * axial i j ν r := by
    refine (triple_corner hij h hkl hm he hf).trans ?_
    have := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two hb)
    linarith only [this]
  have hbp : 0 ≤ c * double i j ν m * axial i j ν r := by positivity
  by_cases hkl : k = l
  swap
  · linarith only [hco hkl he hf, hbp]
  subst hkl
  obtain ⟨w, hw⟩ : ∃ w : Fin 3, k ≠ w := by fin_cases k <;> [use 1; use 0; use 0] <;> decide
  have ht := triangle hij h 0 (Pi.single k (e * r)) (Pi.single k (f * r)) (Pi.single w (1 * r))
  have hq {k : Fin 3} {e : ℤ} (he : e = 1 ∨ e = -1) :
      charge i j 1 ν (Pi.single k (e * r) - 0) ≤ axial i j ν r := by
    refine (charge_le_coord h _ k).trans (axial_anti h ?_)
    rw [sub_zero, Pi.single_eq_same]
    rcases he with rfl | rfl <;> simp
  have hy : charge i j 1 ν (Pi.single w (1 * (r : ℤ)) - 0) = axial i j ν r := by
    have := (Axis.reading_one h i j).smul_axis w r
    simpa [Normal.axis_v, ← Pi.single_smul, axial] using this
  rw [hy] at ht
  have h1 := mul_le_mul (hq (k := k) hf) (hco hw he (.inl rfl)) (nonneg hij h _ _) hp.le
  have h2 := mul_le_mul (hq (k := k) he) (hco hw hf (.inl rfl)) (nonneg hij h _ _) hp.le
  refine le_of_mul_le_mul_left ?_ hp
  linarith only [ht, h1, h2]

/-- A label at distance at least `r` and the point of its largest half axis. -/
theorem triple_arm {r : ℕ} (u : Site) (hu : r ≤ radius u) :
    ∃ (k : Fin 3) (e : ℤ), (e = 1 ∨ e = -1) ∧ Growth.triple i j ν 0 u (Pi.single k (e * r)) ≤
      2 * double i j ν r * (√(axial i j ν (radius u)) * √(axial i j ν r)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => (u k).natAbs)
    Finset.univ_nonempty
  have hr : radius u = (u k).natAbs := le_antisymm
    (Growth.radius_le_iff.mpr fun l => hk l (Finset.mem_univ _)) (Growth.coord_le u k)
  rw [hr] at hu ⊢
  rcases le_total 0 (u k) with hs | hs
  · refine ⟨k, 1, .inl rfl, ?_⟩
    have := triple_axis hij h (u := u) (v := Pi.single k (1 * r)) (k := k) (r := r)
      (by omega) (by simp)
    simpa using this
  · refine ⟨k, -1, .inr rfl, ?_⟩
    have := triple_axis hij h (u := -u) (v := Pi.single k (1 * r)) (k := k) (r := r)
      (by rw [Pi.neg_apply]; omega) (by simp)
    rw [← triple_neg h, neg_neg, ← Pi.single_neg, ← neg_mul] at this
    simpa using this

/-- One double label and two ordinary ones, tensorhardy.md (8), at the origin. -/
theorem triple_chain {r : ℕ} (hr : 64 ≤ r) {c : ℝ} (hc : 1 ≤ c)
    (hg : axial i j ν (r / 16) ≤ c * axial i j ν r) {u v : Site} (hu : r ≤ radius u)
    (hv : r ≤ radius v) :
    Growth.triple i j ν 0 u v ≤ 44 * c * double i j ν (r / 64) *
      √(axial i j ν (radius u) * axial i j ν (radius v)) := by
  have hn := axial_nonneg (i := i) (j := j) h
  have ha := axial_anti (i := i) (j := j) h
  have hp := axial_pos hij h (show 1 ≤ r by omega)
  have hb := double_nonneg (i := i) (j := j) (ν := ν) (r / 64)
  have hbr : double i j ν r ≤ double i j ν (r / 64) := double_anti hij h (by omega)
  have hbm : double i j ν (r / 2) ≤ double i j ν (r / 64) := double_anti hij h (by omega)
  obtain ⟨k, e, he, h1⟩ := triple_arm hij h u hu
  obtain ⟨l, f, hf, h2⟩ := triple_arm hij h v hv
  have h3 := triple_vertex hij h (r := r) (m := r / 2) (by omega) (by omega) hc
    ((ha (by omega)).trans hg) k l he hf
  have hq (k : Fin 3) {e : ℤ} (he : e = 1 ∨ e = -1) :
      charge i j 1 ν (Pi.single k (e * r) - 0) = axial i j ν r := by
    have := (Axis.reading_one h i j).smul_axis k (e * r)
    have hh : (e * (r : ℤ)).natAbs = r := by rcases he with rfl | rfl <;> simp
    rw [hh] at this
    simpa [Normal.axis_v, ← Pi.single_smul, axial] using this
  have hcu : charge i j 1 ν (u - 0) ≤ axial i j ν (radius u) := by
    rw [sub_zero]
    exact (Axis.reading_one h i j).le_axis (Growth.radius_cast _).le
  have hcv : charge i j 1 ν (v - 0) ≤ axial i j ν (radius v) := by
    rw [sub_zero]
    exact (Axis.reading_one h i j).le_axis (Growth.radius_cast _).le
  have t1 := triangle hij h 0 v (Pi.single k (e * r)) (Pi.single l (f * r))
  have t2 := triangle hij h 0 u v (Pi.single k (e * r))
  rw [hq l hf, hq k he] at t1
  rw [hq k he] at t2
  rw [Real.sqrt_mul (hn _)]
  have eu := Real.sq_sqrt (hn (radius u))
  have ev := Real.sq_sqrt (hn (radius v))
  have er := Real.sq_sqrt (hn r)
  have hpr : √(axial i j ν (radius u)) ≤ √(axial i j ν r) := Real.sqrt_le_sqrt (ha hu)
  have hqr : √(axial i j ν (radius v)) ≤ √(axial i j ν r) := Real.sqrt_le_sqrt (ha hv)
  have hs : 0 < √(axial i j ν r) := Real.sqrt_pos.mpr hp
  have hp0 := Real.sqrt_nonneg (axial i j ν (radius u))
  have hq0 := Real.sqrt_nonneg (axial i j ν (radius v))
  have hT := nonneg hij h
  rw [← eu] at hcu
  rw [← ev] at hcv
  rw [← er] at t1 t2 h3
  generalize √(axial i j ν (radius u)) = p at *
  generalize √(axial i j ν (radius v)) = q at *
  generalize √(axial i j ν r) = s at *
  generalize double i j ν (r / 64) = b at *
  have g1 : Growth.triple i j ν 0 u (Pi.single k (e * r)) ≤ 2 * b * (p * s) :=
    h1.trans (by gcongr)
  have g2 : Growth.triple i j ν 0 v (Pi.single l (f * r)) ≤ 2 * b * (q * s) :=
    h2.trans (by gcongr)
  have g3 : Growth.triple i j ν 0 (Pi.single k (e * r)) (Pi.single l (f * r)) ≤
      8 * c * b * s ^ 2 := h3.trans (by gcongr)
  have g4 : Growth.triple i j ν 0 v (Pi.single k (e * r)) ≤ 20 * c * b * (q * s) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
    have a1 := mul_le_mul_of_nonneg_left g2 (sq_nonneg s)
    have a2 := mul_le_mul hcv g3 (hT _ _) (sq_nonneg q)
    have a3 : q ^ 2 * (8 * c * b * s ^ 2) ≤ q * s * (8 * c * b * s ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hqr hq0
    have a4 : s ^ 2 * (2 * b * (q * s)) ≤ c * (s ^ 2 * (2 * b * (q * s))) :=
      le_mul_of_one_le_left (by positivity) hc
    linarith only [t1, a1, a2, a3, a4]
  refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
  have a1 := mul_le_mul hcv g1 (hT _ _) (sq_nonneg q)
  have a2 := mul_le_mul hcu g4 (hT _ _) (sq_nonneg p)
  have a3 : q ^ 2 * (2 * b * (p * s)) ≤ c * (s ^ 2 * (2 * b * (p * q))) := by
    refine le_trans (le_of_eq_of_le (b := q * (q * (2 * b * (p * s)))) (by ring)
      (mul_le_mul_of_nonneg_right hqr (by positivity))) ?_
    refine (le_of_eq (by ring)).trans (le_mul_of_one_le_left (by positivity) hc)
  have a4 : p ^ 2 * (20 * c * b * (q * s)) ≤ s ^ 2 * (20 * c * b * (p * q)) := by
    refine (le_of_eq_of_le (b := p * (p * (20 * c * b * (q * s)))) (by ring)
      (mul_le_mul_of_nonneg_right hpr (by positivity))).trans (le_of_eq (by ring))
  linarith only [t2, a1, a2, a3, a4]

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Weak.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble

/-! Estimate a reflected strip using only the correlations of its
current row. The sum of squares is used at the outer radius alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Length.Return (Active)
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
open Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection.Strip
open scoped Topology

section

open NonGaussian.Pairing

variable {V : Type} [Fintype V] (u : Fin 2 → V → Site) (c : V → Fin 2)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℝ}

theorem power_le (hν : Active ν) (ha : 0 ≤ a) (n : ℕ) :
    (∫ σ, overlap u c a σ ^ n ∂ν.toMeasure) ≤
      ∑ w : Fin n → V, pairSum (fun i j =>
        wick u c ν a ((slots n) i).2 ((slots n) j).2 (w (arg (slots n) i))
          (w (arg (slots n) j))) Finset.univ := by
  rw [powers]
  refine Finset.sum_le_sum fun w _ => ?_
  let l (i : Fin (n*2)) := c (w (arg (slots n) i))
  let z (i : Fin (n*2)) := u ((slots n) i).2 (w (arg (slots n) i))
  have h := (Weak.spinMoment_bound hν l z).2
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg ha n)).trans_eq
    (scaled (sameColor l (fun i j => twoPoint ν (z j-z i)/2)) a
      (s := Finset.univ) (n := n) (by simp)).symm

theorem moment [Nonempty V] (hν : Active ν) (ha : 0 ≤ a)
    {A : ℝ} (hA : 0 ≤ A)
    (hpos : ∀ b d v w, 0 ≤ wick u c ν a b d v w)
    (ht : ∀ b d, b ≠ d → (∑ v, wick u c ν a b d v v) ≤ A)
    (hh : ∀ b d, (∑ v, ∑ w, wick u c ν a b d v w ^ 2) ≤ (1/8 : ℝ)^2)
    {N : ℕ} (hN : A ≤ (N:ℝ)/4) (n : ℕ) :
    (∫ σ, overlap u c a σ ^ n ∂ν.toMeasure) ≤
      (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n) := by
  classical
  let e := slots n
  refine (power_le u c hν ha n).trans ?_
  have ht' (i j : Fin (n*2)) (hne : i ≠ j) (hij : arg e i = arg e j) :
      (∑ v, wick u c ν a (e i).2 (e j).2 v v) ≤ A :=
    ht _ _ fun he => hne (e.injective (Prod.ext hij he))
  refine (placements e (fun i j => wick u c ν a (e i).2 (e j).2)
    (fun _ _ => hpos _ _) ht' (fun _ _ => hh _ _) (by norm_num)).trans ?_
  exact trace_series e hA hN (by simp)

theorem overlap_le [Nonempty V] (hν : Active ν) (ha : 0 ≤ a)
    {A : ℝ} (hA : 0 ≤ A)
    (hpos : ∀ b d v w, 0 ≤ wick u c ν a b d v w)
    (ht : ∀ b d, b ≠ d → (∑ v, wick u c ν a b d v v) ≤ A)
    (hh : ∀ b d, (∑ v, ∑ w, wick u c ν a b d v w ^ 2) ≤ (1/8 : ℝ)^2)
    {N : ℕ} (hN : A ≤ (N:ℝ)/4) :
    (∫ σ, Real.exp (overlap u c a σ) ∂ν.toMeasure) ≤ (2:ℝ)^N * 2 :=
  exponential (continuous_overlap u c a) N (moment u c hν ha hA hpos ht hh hN)

end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ} {a : ℤ} {E : Finset Site}
  {T D : ℝ}

theorem pos (hν : Active ν) (T : ℝ) (r : ℕ) :
    0 ≤ rate ν T r := div_nonneg (by positivity) (hν.boxSum_pos _).le

theorem entry (hν : Active ν) (T : ℝ) (r : ℕ)
    (a : ℤ) (b d : Fin 2) (v w : Label E) :
    0 ≤ wick (location a E) (color E) ν (rate ν T r) b d v w ∧
    wick (location a E) (color E) ν (rate ν T r) b d v w ≤
      (T^2 / boxSum ν (2*(3*r))) * twoPoint ν (side a d w.1.val - side a b v.1.val) := by
  have hx := hν.boxSum_pos (2*(3*r))
  have hy := hν.twoPoint_nonneg (side a d w.1.val - side a b v.1.val)
  unfold wick rate location
  split
  · exact ⟨by positivity, le_of_eq (by ring)⟩
  · rw [mul_zero]
    exact ⟨le_rfl, by positivity⟩

theorem rate_sum (h : Strip r n a E) (hν : Active ν)
    (T : ℝ) (b d : Fin 2) (v : Label E) :
    (∑ w, wick (location a E) (color E) ν (rate ν T r) b d v w ^ 2) ≤
      (T^2 / boxSum ν (2*(3*r)))^2 * (2 * ∑ z ∈ box (2*(3*r)), twoPoint ν z ^ 2) := by
  let z := side a b v.1.val
  let G (w : Site) := twoPoint ν (w-z)^2
  have hm : ∀ w ∈ E.image (side a d), w-z ∈ box (2*(3*r)) := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact h.near b d v.1.property hy
  have ht : (∑ w ∈ E, G (side a d w)) ≤ ∑ w ∈ box (2*(3*r)), twoPoint ν w ^ 2 := by
    rw [← Finset.sum_image (f := G) (injective a d).injOn]
    exact translated_square ν hm
  have hu : (∑ w : Label E, G (side a d w.1.val)) ≤
      2 * ∑ w ∈ box (2*(3*r)), twoPoint ν w ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht zero_le_two)
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort E, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simp [two_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have he := entry hν T r a b d v w
  exact (pow_le_pow_left₀ he.1 he.2 2).trans_eq (mul_pow _ _ _)

theorem energy (h : Strip r n a E) (hν : Active ν)
    (hD : 0 ≤ D) (hb : (∑ z ∈ box (2*(3*r)), twoPoint ν z ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3))
    (hn : 2048 * D * T^4 ≤ (n:ℝ)) (b d : Fin 2) :
    (∑ v, ∑ w, wick (location a E) (color E) ν (rate ν T r) b d v w ^ 2) ≤
      (1/8 : ℝ)^2 := by
  let R := 2*(3*r)
  let X := boxSum ν R
  have hX : 0 < X := hν.boxSum_pos R
  have hp : 0 < n := lt_of_lt_of_le (by decide) h.large
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hr : 0 < (R:ℝ) := by
    have := h.size
    exact_mod_cast (show 0 < R by unfold R; omega)
  refine (Finset.sum_le_sum fun v _ => (rate_sum h hν T b d v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb zero_le_two) (sq_nonneg _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := (le_div_iff₀' hp').mpr h.card_mul
  change (Fintype.card (Label E) : ℝ) * ((T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3)))) ≤ _
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3))))).trans ?_
  change 16 * (R:ℝ)^3 / n * ((T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3)))) ≤ _
  field_simp
  linarith only [hn]

theorem trace (h : Strip r n a E) (hν : Active ν)
    (T : ℝ) (b d : Fin 2) (hbd : b ≠ d) :
    (∑ v, wick (location a E) (color E) ν (rate ν T r) b d v v) ≤ traceCost n T := by
  let R := 2*(3*r)
  let X := boxSum ν R
  let K := 12*n
  have hp : 0 < n := lt_of_lt_of_le (by decide) h.large
  have hR : 0 < R := by have := h.size; unfold R; omega
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hk : 0 < K := by unfold K; omega
  have hc : R ≤ K*(r/n) := by
    have hm := (floor_geometry h.large h.size).2.2.2
    unfold R K
    nlinarith only [hm]
  have hx : 0 < X := hν.boxSum_pos R
  have hm (v : Label E) : wick (location a E) (color E) ν (rate ν T r) b d v v ≤
      (T^2 / X) * (pointDecayConstant * (K:ℝ)^3 * (X / (R:ℝ)^3)) := by
    refine (entry hν T r a b d v v).2.trans ?_
    exact mul_le_mul_of_nonneg_left (White.outside hν hR hk hc (h.far hbd v.1.property))
      (show 0 ≤ T^2 / X by positivity)
  refine (Finset.sum_le_sum fun v _ => hm v).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hl : (Fintype.card (Label E) : ℝ) ≤ 16 * (R:ℝ)^3 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp : (1:ℝ) ≤ n)).trans h.card_mul
  have := pointDecayConstant_pos
  refine (mul_le_mul_of_nonneg_right hl (by positivity :
    0 ≤ (T^2 / X) * (pointDecayConstant * (K:ℝ)^3 * (X / (R:ℝ)^3)))).trans_eq ?_
  change _ = 16 * T^2 * pointDecayConstant * (K:ℝ)^3
  field_simp

theorem bound (h : Strip r n a E) (hν : Active ν)
    (hD : 0 ≤ D) (hb : (∑ z ∈ box (2*(3*r)), twoPoint ν z ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3))
    (hn : 2048 * D * T^4 ≤ (n:ℝ)) {N : ℕ} (hN : traceCost n T ≤ (N:ℝ)/4) :
    (∫ σ, Real.exp ((2 * T^2 / boxSum ν (2*(3*r))) *
        ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i)
        ∂ν.toMeasure) ≤ (2:ℝ)^N * 2 := by
  rcases E.eq_empty_or_nonempty with he|he
  · have hh : 1 ≤ (2:ℝ)^N * 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_two
    simpa only [he, Finset.sum_empty, mul_zero, Real.exp_zero,
      integral_const, probReal_univ, one_smul] using hh
  have : Nonempty (Label E) := ⟨⟨⟨he.choose,he.choose_spec⟩,0⟩⟩
  refine le_trans ?_ (overlap_le (location a E) (color E) hν (pos hν T r)
    (traceCost_nonneg n T) (fun b d v w => (entry hν T r a b d v w).1)
    (trace h hν T) (energy h hν hD hb hn) hN)
  apply le_of_eq
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have heq : overlap (location a E) (color E) (rate ν T r) σ =
      rate ν T r * ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i *
        (σ (axisReflection 0 (2*a) x)).val i := by
    rw [overlap, Fintype.sum_prod_type]
    exact congrArg (rate ν T r * ·) (Finset.sum_coe_sort E
      (fun x => ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i))
  exact (congrArg Real.exp heq).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price
end

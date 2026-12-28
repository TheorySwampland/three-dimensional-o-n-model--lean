module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport

/-!
# Uniform trace and square estimates for a thin strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open Threshold (boxSum_pos twoPoint_nonneg)


namespace Strip

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ} {a : ℤ} {E : Finset Site}
  {T D : ℝ}

def location (a : ℤ) (E : Finset Site) (b : Fin 2) (v : Label E) := side a b v.1.val

def color (E : Finset Site) (v : Label E) := v.2

def rate (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ) :=
  2 * T^2 / boxSum ν (2*(3*r))

theorem pos (hν : IsFreeBoundaryState betaChi ν) (T : ℝ) (r : ℕ) :
    0 ≤ rate ν T r := div_nonneg (by positivity) (boxSum_pos hν _).le

theorem entry (hν : IsFreeBoundaryState betaChi ν) (T : ℝ) (r : ℕ)
    (a : ℤ) (b d : Fin 2) (v w : Label E) :
    0 ≤ wick (location a E) (color E) ν (rate ν T r) b d v w ∧
    wick (location a E) (color E) ν (rate ν T r) b d v w ≤
      (T^2 / boxSum ν (2*(3*r))) * twoPoint ν (side a d w.1.val - side a b v.1.val) := by
  have hx := boxSum_pos hν (2*(3*r))
  have hy := twoPoint_nonneg hν (side a d w.1.val - side a b v.1.val)
  unfold wick rate location
  split
  · exact ⟨by positivity, le_of_eq (by ring)⟩
  · rw [mul_zero]
    exact ⟨le_rfl, by positivity⟩

theorem rate_sum (h : Strip r n a E) (hν : IsFreeBoundaryState betaChi ν)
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

theorem energy (h : Strip r n a E) (hν : IsFreeBoundaryState betaChi ν)
    (hD : 0 ≤ D) (hb : (∑ z ∈ box (2*(3*r)), twoPoint ν z ^ 2) ≤
      D * (boxSum ν (2*(3*r)) ^ 2 / ((2*(3*r) : ℕ) : ℝ)^3))
    (hn : 2048 * D * T^4 ≤ (n:ℝ)) (b d : Fin 2) :
    (∑ v, ∑ w, wick (location a E) (color E) ν (rate ν T r) b d v w ^ 2) ≤
      (1/8 : ℝ)^2 := by
  let R := 2*(3*r)
  let X := boxSum ν R
  have hX : 0 < X := boxSum_pos hν R
  have hp : 0 < n := lt_of_lt_of_le (by decide) h.large
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hr : 0 < (R:ℝ) := by
    have := h.size
    exact_mod_cast (show 0 < R by unfold R; omega)
  refine (Finset.sum_le_sum fun v _ => (h.rate_sum hν T b d v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb zero_le_two) (sq_nonneg _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := (le_div_iff₀' hp').mpr h.card_mul
  change (Fintype.card (Label E) : ℝ) * ((T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3)))) ≤ _
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3))))).trans ?_
  change 16 * (R:ℝ)^3 / n * ((T^2 / X)^2 * (2 * (D * (X^2 / (R:ℝ)^3)))) ≤ _
  field_simp
  linarith only [hn]

/-- A loop pairs opposite sides at the same label. The separation
by the strip width suffices here, with no smallness requirement. -/
def traceCost (n : ℕ) (T : ℝ) :=
  16 * T^2 * pointDecayConstant * ((12*n:ℕ) : ℝ)^3

theorem traceCost_nonneg (n : ℕ) (T : ℝ) : 0 ≤ traceCost n T := by
  have := pointDecayConstant_pos
  unfold traceCost
  positivity

theorem trace (h : Strip r n a E) (hν : IsFreeBoundaryState betaChi ν)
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
  have hx : 0 < X := boxSum_pos hν R
  have hm (v : Label E) : wick (location a E) (color E) ν (rate ν T r) b d v v ≤
      (T^2 / X) * (pointDecayConstant * (K:ℝ)^3 * (X / (R:ℝ)^3)) := by
    refine (entry hν T r a b d v v).2.trans ?_
    exact mul_le_mul_of_nonneg_left (outside hν hR hk hc (h.far hbd v.1.property))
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

theorem bound (h : Strip r n a E) (hν : IsFreeBoundaryState betaChi ν)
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
    (h.trace hν T) (h.energy hν hD hb hn) hN)
  apply le_of_eq
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have heq : overlap (location a E) (color E) (rate ν T r) σ =
      rate ν T r * ∑ x ∈ E, ∑ i : Fin 2, (σ x).val i *
        (σ (axisReflection 0 (2*a) x)).val i := by
    rw [overlap, Fintype.sum_prod_type]
    exact congrArg (rate ν T r * ·) (Finset.sum_coe_sort E
      (fun x => ∑ i : Fin 2, (σ x).val i * (σ (axisReflection 0 (2*a) x)).val i))
  exact (congrArg Real.exp heq).symm

end Strip

open Strip (traceCost)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem control_of_bubble (hν : IsFreeBoundaryState betaChi ν)
    {D : ℝ} (hD : 0 < D) (hb : ∀ R : ℕ, 1 ≤ R →
      (∑ z ∈ box R, twoPoint ν z ^ 2) ≤ D * (boxSum ν R ^ 2 / (R:ℝ)^3)) (T : ℝ) :
    Control ν T := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max 2 (2048 * D * T^4))
  obtain ⟨hn',hs⟩ := max_le_iff.mp hn
  have hl : 2 ≤ n := by exact_mod_cast hn'
  obtain ⟨N,hN⟩ := exists_nat_ge (4 * traceCost n T)
  refine ⟨n, (2:ℝ)^N * 2, hl, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n] with r hr
  intro a E he ha
  have h : Strip r n a E := ⟨hl,hr,he,ha⟩
  exact h.bound hν hD.le (hb _ (by omega)) hs (by linarith only [hN])

/-- The full strength may be arbitrary. Only the strip width must
be chosen in response to that strength and the bubble estimate. -/
theorem control (hν : IsFreeBoundaryState betaChi ν) {η L : ℝ} (hη : 0 < η)
    (hL : 0 < L) (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N)
    (T : ℝ) (_hT : 0 < T) : Control ν T := by
  obtain ⟨D,hD,hb⟩ := bubble_le hν hη hL hg
  exact control_of_bubble hν hD hb T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end

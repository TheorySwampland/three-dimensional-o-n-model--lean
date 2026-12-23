module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Hold

/-! The mean time below a plane inside a larger ball is at most a constant times the geometric mean of the two potentials. The first part uses the persistence bound and the rest is paid by the visits to the larger ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {x e : Space} {l b M Q : ℝ} {n : ℕ}

/-- The part of a ball below a plane. -/
def lower (e : Space) (l b : ℝ) : Set Space := {y | ‖y‖ < b ∧ height e y < 2*l}

theorem measurable_lower (e : Space) (l b : ℝ) : MeasurableSet (lower e l b) :=
  (measurableSet_lt measurable_norm measurable_const).inter
    (measurableSet_lt (measurable_height e) measurable_const)

theorem Step.lower_mass (h : Step U k c) (hU : Decreasing U) (hl : 0 < l)
    (hM : 1 ≤ M) (hm : c * mass U l ≤ ENNReal.ofReal M) (he : ‖e‖ = 1) (hx : ‖x‖ ≤ l) (n : ℕ) :
    occupy k (lower e l b) x n univ ≤ ENNReal.ofReal (400 * √(M/((n:ℝ)+1))) := by
  have := h.shadow_finite e
  have hs : below n (2*l-height e x) ⊆ below n (3*l) := by
    intro z hz j hj hn
    refine (hz j hj hn).trans_le ?_
    have hh := (abs_le.mp ((abs_real_inner_le_norm e x).trans (by rw [he,one_mul]))).1
    change -‖x‖ ≤ height e x at hh
    linarith only [hh,hx]
  exact (h.confined (measurable_lower e l b) (fun y hy => hy.2) n).trans
    ((measure_mono hs).trans (h.hold hU hl hM hm he n))

theorem Step.stay_le (h : Step U k c) (hU : Decreasing U) (hl : 0 < l)
    (hM : 1 ≤ M) (hm : c * mass U l ≤ ENNReal.ofReal M) (hQ : M ≤ Q)
    (hq : c * mass U b ≤ ENNReal.ofReal Q) (he : ‖e‖ = 1) (hx : ‖x‖ ≤ l) :
    stay k (lower e l b) x ≤ ENNReal.ofReal (1600 * √(M*Q)) := by
  have hM' := zero_lt_one.trans_le hM
  have hQ' := hM'.trans_le hQ
  let N := ⌊Q⌋₊
  have h₁ : (N:ℝ) ≤ Q := Nat.floor_le hQ'.le
  have h₂ : Q < (N:ℝ)+1 := Nat.lt_floor_add_one Q
  have hn : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hs := h.lower_mass (b := b) hU hl hM hm he hx
  have hv := h.visits hU (measurable_lower e l b) (x := x) (t := b)
    (fun y hy => mem_ball_zero_iff.mpr hy.1) N
  have ht := Summable.sum_add_tsum_nat_add' (f := fun n => occupy k (lower e l b) x n univ)
    (k := N+1) CompleteLattice.summable
  rw [stay,← ht]
  have ha : (∑ i ∈ Finset.range (N+1), occupy k (lower e l b) x i univ) ≤
      ENNReal.ofReal (1200 * √(M*Q)) := by
    refine (Finset.sum_le_sum fun i _ => hs i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have hi (i : ℕ) : 400 * √(M/((i:ℝ)+1)) = (400*√M) * (1/√((i:ℝ)+1)) := by
      rw [Real.sqrt_div hM'.le]
      ring
    simp only [hi,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (root_sum (N+1)) (by positivity)).trans ?_
    have hr : √((N+1:ℕ):ℝ) ≤ 3/2 * √Q := by
      rw [show (3/2:ℝ) = √((3/2)^2) from (Real.sqrt_sq (by norm_num)).symm,
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      linarith only [h₁,hM,hQ]
    rw [Real.sqrt_mul hM'.le]
    have := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg M)
    nlinarith only [this]
  have hb : (∑' i, occupy k (lower e l b) x (i+(N+1)) univ) ≤
      ENNReal.ofReal (400 * √(M*Q)) := by
    have he' (i : ℕ) : i+(N+1) = N+i+1 := by omega
    simp only [he']
    refine hv.trans ((mul_le_mul' hq (hs N)).trans ?_)
    rw [← ENNReal.ofReal_mul hQ'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : Q * √(M/((N:ℝ)+1)) ≤ √(M*Q) := by
      rw [← Real.sqrt_sq hQ'.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hQ'.le]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc,div_le_iff₀ hn]
      have := mul_le_mul_of_nonneg_left h₂.le (mul_pos hM' hQ').le
      nlinarith only [this]
    linarith only [hr]
  refine (add_le_add ha hb).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end

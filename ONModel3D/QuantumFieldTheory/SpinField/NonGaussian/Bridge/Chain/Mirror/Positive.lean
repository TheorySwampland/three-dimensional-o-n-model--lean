module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Wave

/-! The quadratic form of the doubly marked bridges is nonnegative on every real combination of the windows whose centred hyperbolic moments are asymptotically nonnegative. Centre at half of the leading growth of the two single marks and let the source grow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set
open scoped ENNReal Topology
open Signed (Trial Sequence)
variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] {ι : Type} {U : Ultrafilter ι}
  {A : ι → Trial J} {a b : J} {R : ℝ} {V X Y T : P → P → ℝ} {s : ∀ i, Windows (A i) P}

theorem series_zero (p v : ℝ) : HasSum (fun k : ℕ => p^k / k.factorial * v^k) (Real.exp (p*v)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (p*v)
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun k => by rw [mul_pow]; ring

theorem series_one (p v : ℝ) :
    HasSum (fun k : ℕ => p^k / k.factorial * (k * v^(k-1))) (p * Real.exp (p*v)) := by
  have h := (series_zero p v).mul_left p
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  refine h.congr_fun fun k => ?_
  rw [Nat.add_sub_cancel,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem series_two (p v : ℝ) :
    HasSum (fun k : ℕ => p^k / k.factorial * (k * (k-1) * v^(k-2))) (p^2 * Real.exp (p*v)) := by
  have h := (series_one p v).mul_left p
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  rw [show p^2 * Real.exp (p*v) = p * (p * Real.exp (p*v)) by ring]
  refine h.congr_fun fun k => ?_
  rw [show k+1-2 = k-1 by omega,Nat.factorial_succ]
  push_cast
  field_simp
  ring

def total (R v x y z τ c : ℝ) :=
  Real.exp (τ^2*v) * (R + τ^2*z + τ^4*(x*y) - c*(τ^2*(x+y)) + c^2)

theorem total_sum (R v x y z τ c : ℝ) :
    HasSum (fun k : ℕ => τ^(2*k) / k.factorial * (double R k v x y z -
      c * (single k v x + single k v y) + c^2 * v^k)) (total R v x y z τ c) := by
  have h := (((((series_zero (τ^2) v).mul_left R).add ((series_one (τ^2) v).mul_left z)).add
    ((series_two (τ^2) v).mul_left (x*y))).sub
      ((series_one (τ^2) v).mul_left (c*(x+y)))).add ((series_zero (τ^2) v).mul_left (c^2))
  rw [show total R v x y z τ c = R * Real.exp (τ^2*v) + z * (τ^2 * Real.exp (τ^2*v)) +
    x*y * ((τ^2)^2 * Real.exp (τ^2*v)) - c*(x+y) * (τ^2 * Real.exp (τ^2*v)) +
      c^2 * Real.exp (τ^2*v) by unfold total; ring]
  refine h.congr_fun fun k => ?_
  rw [double,single,single,pow_mul]
  ring

theorem wave_limit (h : Sequence A U) (hr : Reads U s a b R V X Y T) (hab : a ≠ b)
    (d : P → ℝ) (τ c : ℝ) :
    Tendsto (fun i => wave (A i).graph (A i).W a b ((s i).blend d) τ c) U
      (𝓝 (total R (quad V d) (quad X d) (quad Y d) (quad T d) τ c)) := by
  obtain ⟨K₁,c₁,_,_,h₁⟩ := dominated h s d {a,b}
  obtain ⟨K₂,c₂,_,_,h₂⟩ := dominated h s d {a}
  obtain ⟨K₃,c₃,_,_,h₃⟩ := dominated h s d {b}
  obtain ⟨K₄,c₄,_,_,h₄⟩ := dominated h s d ∅
  let B (k : ℕ) := (τ^2)^k / k.factorial * (K₁*c₁^k + |c| * (K₂*c₂^k + K₃*c₃^k) + c^2 * (K₄*c₄^k))
  have hB : Summable B := by
    have hs := (((series_zero (τ^2) c₁).summable.mul_left K₁).add
      (((series_zero (τ^2) c₂).summable.mul_left (|c| * K₂)).add
        ((series_zero (τ^2) c₃).summable.mul_left (|c| * K₃)))).add
          ((series_zero (τ^2) c₄).summable.mul_left (c^2*K₄))
    exact hs.congr fun k => by unfold B; ring
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := (U : Filter ι)) (bound := B)
    (f := fun i k => τ^(2*k) / k.factorial * combined (A i).graph (A i).W a b ((s i).blend d) c k)
    hB (fun k => ((((signed_both h hr d k hab).sub (((signed_left h hr d k).add
      (signed_left h hr.swap d k)).const_mul c)).add ((signed_none h hr d k).const_mul (c^2)))).const_mul
        (τ^(2*k) / k.factorial)) (by
      filter_upwards [h₁,h₂,h₃,h₄] with i h₁ h₂ h₃ h₄ k
      rw [Real.norm_eq_abs,abs_mul,pow_mul,abs_of_nonneg (show 0 ≤ (τ^2)^k / k.factorial by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h₁ k) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (h₂ k) (h₃ k)))
          (abs_nonneg c)
      · rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
        exact mul_le_mul_of_nonneg_left (h₄ k) (sq_nonneg c))
  rw [(total_sum R _ _ _ _ τ c).tsum_eq] at ht
  exact ht.congr fun i => (wave_sum (A i).graph hab _ τ c).tsum_eq

/-- Asymptotic positivity of the centred hyperbolic moments gives a nonnegative doubly marked
bridge form at the coefficients d. -/
theorem positive (h : Sequence A U) (hr : Reads U s a b R V X Y T) (hab : a ≠ b) (d : P → ℝ)
    (hp : ∀ τ c ε : ℝ, 0 < ε → ∀ᶠ i in U,
      -ε ≤ wave (A i).graph (A i).W a b ((s i).blend d) τ c) : 0 ≤ quad T d := by
  have hn (τ c : ℝ) : 0 ≤ R + τ^2*quad T d + τ^4*(quad X d*quad Y d) -
      c*(τ^2*(quad X d+quad Y d)) + c^2 := by
    have ht : 0 ≤ total R (quad V d) (quad X d) (quad Y d) (quad T d) τ c := by
      refine le_of_forall_pos_le_add fun ε he => ?_
      have := ge_of_tendsto (wave_limit h hr hab d τ c) (hp τ c ε he)
      linarith only [this]
    exact nonneg_of_mul_nonneg_right ht (Real.exp_pos _)
  by_contra! hz
  obtain ⟨n,hn'⟩ := exists_nat_gt (R / -quad T d)
  have hq := (div_lt_iff₀ (neg_pos.mpr hz)).mp hn'
  have hs := hn (Real.sqrt n) ((n:ℝ)*(quad X d+quad Y d)/2)
  have h₂ : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2)^2 by ring,h₂] at hs
  linarith only [hs,hq,sq_nonneg ((n:ℝ)*(quad X d-quad Y d)),
    show (R + n*quad T d + n^2*(quad X d*quad Y d) - n*(quad X d+quad Y d)/2*(n*(quad X d+quad Y d)) +
      (n*(quad X d+quad Y d)/2)^2 : ℝ) = R + n*quad T d - (n*(quad X d-quad Y d))^2/4 by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end

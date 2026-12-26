module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum

/-! Recover each coefficient of the far word. Subtract the moving
multiple of the limiting coefficients before induction, so the
multiplier only needs a bound. The last coefficient tends to one
after removing the common scalar from each row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter
open scoped Topology
open Collision.Ring (factor factor_pos)

variable {ι : Type*} {L : Filter ι} {Δ : ℝ} {a c : ι → ℕ → ℝ} {b : ℕ → ℝ}

private theorem triangular_zero (hb : b 0 = 1)
    (hc : ∀ j, Tendsto (fun i => c i j) L (𝓝 (b j)))
    (he : ∀ k, Tendsto (fun i => sum Δ (a i) (c i) k) L (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => a i k) L (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let rest (i : ι) := ∑ j ∈ Finset.range k, (k.choose j : ℝ) *
      ((k+1).choose (j+1) : ℝ) * a i j * c i (k-j)
    have hr : Tendsto rest L (𝓝 0) := by
      unfold rest
      rw [← Finset.sum_const_zero (s := Finset.range k)]
      refine tendsto_finsetSum _ fun j hj => ?_
      simpa only [mul_zero, zero_mul] using
        ((ih j (Finset.mem_range.mp hj)).const_mul
          ((k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ))).mul (hc (k-j))
    have hs : Tendsto (fun i => rest i + a i k * c i 0) L (𝓝 0) := by
      have h := ((he k).mul_const ((2:ℝ)^(k+(k+1)))).div_const (factor Δ 2 ^ (k+1))
      rw [zero_mul, zero_div] at h
      refine h.congr fun i => ?_
      rw [sum_succ, div_mul_cancel₀ _ (by positivity),
        mul_div_cancel_left₀ _ (pow_ne_zero _ (factor_pos Δ (by norm_num : (0:ℝ) < 2)).ne')]
    have h0 := hc 0
    rw [hb] at h0
    have hk := (hs.sub hr).div h0 one_ne_zero
    rw [sub_zero, zero_div] at hk
    refine hk.congr' ?_
    filter_upwards [h0.eventually_ne one_ne_zero] with i hi
    simp only [Pi.div_apply, add_sub_cancel_left, mul_div_cancel_right₀ _ hi]

theorem triangular {g : ι → ℝ} (hb : b 0 = 1)
    (hc : ∀ j, Tendsto (fun i => c i j) L (𝓝 (b j)))
    (hg : ∀ᶠ i in L, |g i| ≤ 2)
    (he : ∀ k, Tendsto (fun i => sum Δ (a i) (c i) k - total Δ b k * g i) L (𝓝 0))
    (k : ℕ) : Tendsto (fun i => a i k - b (k+1) * g i) L (𝓝 0) := by
  rw [show (fun i => a i k - b (k+1) * g i) = (fun i => a i k - g i * b (k+1)) by
    funext i; rw [mul_comm]]
  refine triangular_zero (Δ := Δ) (a := fun i j => a i j - g i * b (j+1)) hb hc ?_ k
  intro l
  have ht : Tendsto (fun i => sum Δ (fun j => b (j+1)) (c i) l) L (𝓝 (total Δ b l)) :=
    tendsto_sum Δ l (a := fun j _ => b (j+1)) (b := fun j i => c i j)
      (fun _ => tendsto_const_nhds) hc
  have hd := ht.const_sub (total Δ b l)
  rw [sub_self] at hd
  have hm := hd.zero_mul_isBoundedUnder_le (g := g)
    (isBoundedUnder_of_eventually_le (a := 2) (by simpa only [Function.comp_apply, Real.norm_eq_abs]
      using hg))
  have hf := (he l).add hm
  rw [add_zero] at hf
  refine hf.congr fun i => ?_
  rw [sum_sub, sum_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

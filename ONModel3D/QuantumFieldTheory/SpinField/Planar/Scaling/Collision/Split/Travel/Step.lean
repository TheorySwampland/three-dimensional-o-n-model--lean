module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Step.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Bound

/-! Move a whole charge group one step away from the opposite group.
Reflection pairs each diagonal with a word of the opposite sign.
The separation is only across the cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel

open NonGaussian
open NonGaussian.Harmonic (Label)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : State} {k b : ℕ} {t M : ℝ} {u v : Fin k → Site}

private theorem across (n : Normal) (d : ℤ) (hu : ∀ i, d + (b:ℤ) ≤ n.ht (u i))
    (i j : Fin k) : (b:ℝ) ≤ ‖u i - n.mirror d (u j)‖ := by
  have h := (abs_le.mp (n.ht_bound (u i) (n.mirror d (u j)))).2
  rw [n.ht_mirror,dist_eq_norm] at h
  have hi : (d:ℝ) + b ≤ n.ht (u i) := by exact_mod_cast hu i
  have hj : (d:ℝ) + b ≤ n.ht (u j) := by exact_mod_cast hu j
  push_cast at h
  linarith only [hi,hj,h]

private theorem scaled_sqrt {X Y T D : ℝ} (ht : 0 ≤ T) (hx : 0 ≤ X)
    (hy : 0 ≤ Y) (h₁ : T * X ≤ D) (h₂ : T * Y ≤ D) :
    T * Real.sqrt (X * Y) ≤ D := by
  have hd := (mul_nonneg ht hx).trans h₁
  have h := Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (mul_nonneg ht hy) hd)
  rw [mul_mul_mul_comm T X T Y, Real.sqrt_mul (mul_self_nonneg T), Real.sqrt_mul_self ht,
    Real.sqrt_mul_self hd] at h
  exact h

/-- Translation of the whole lower group. Neither group needs any
internal separation, even for the reflected diagonal estimates. -/
theorem step (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t) (hm : 0 ≤ M)
    (hM : ∀ w : Site, (b:ℝ) ≤ ‖w‖ → t^2 * twoPoint ν w ≤ M)
    (n : Normal) (d : ℤ)
    (hu : ∀ i, n.ht (u i) ≤ d - 3 * (b:ℤ)) (hv : ∀ i, d + (b:ℤ) ≤ n.ht (v i)) :
    |sites ν t (fun i => u i - n.v) v - sites ν t u v| ≤
      2 * ((k.factorial:ℝ) * M^k / ((b:ℝ)+1)) := by
  let P := fun _ : Fin k => Label.plus
  let N := fun _ : Fin k => Label.minus
  let U := n.mirror (d-b) ∘ u
  have hU (i) : d + (b:ℤ) ≤ n.ht (U i) := by
    rw [show U i = n.mirror (d-b) (u i) from rfl,n.ht_mirror]
    specialize hu i
    omega
  have diag (x : Fin k → Site) (hx : ∀ i, d + (b:ℤ) ≤ n.ht (x i)) :
      t^(k+k) * Harmonic.Word.diagonal ν 0 n d P x ≤ (k.factorial:ℝ) * M^k := by
    have h := sites_le hν t x (n.mirror d ∘ x) hm (fun i j => hM _ (across n d hx i j))
    rw [sites_eq_kernel] at h
    exact h
  have he := scaled_sqrt (pow_nonneg ht (k+k))
    (show 0 ≤ Harmonic.Word.diagonal ν 0 n d P v from Harmonic.kernel_nonneg hν ..)
    (show 0 ≤ Harmonic.Word.diagonal ν 0 n d P U from Harmonic.kernel_nonneg hν ..)
    (diag v hv) (diag U hU)
  have hv' : Harmonic.Word.Above n d v := fun i => (by omega : d ≤ d + (b:ℤ)).trans (hv i)
  have hu' : Harmonic.Word.Above n d U := fun i => (by omega : d ≤ d + (b:ℤ)).trans (hU i)
  have h := Harmonic.Word.travel hν (j := b) (y := u) hv' hu' 0 1 P N
  have hs (x : Fin k → Site) : sites ν t x v = sites ν t v x := by
    rw [sites, sites, siteMoment_symm hν]
  rw [hs, hs u, sites_eq_kernel, sites_eq_kernel, abs_sub_comm, ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg ht _)]
  have hu₁ : (fun i => -(↑(1:ℕ):ℤ) • n.v + u i) = fun i => u i - n.v := by
    funext i
    rw [Nat.cast_one,neg_one_smul,add_comm,sub_eq_add_neg]
  rw [hu₁, Nat.cast_one,one_div_mul_eq_div] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg ht _)).trans ?_
  rw [mul_left_comm,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) he (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) b])) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel

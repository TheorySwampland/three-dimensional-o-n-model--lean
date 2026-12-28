module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Step.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Step

/-! One step of a reflected packet at the inverse temperature of
the current row. The reflected diagonal and both original words
belong to the same state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel

open NonGaussian
open Collision (State)
open Collision.Split (sites)
open Collision.Split.Travel (across scaled_sqrt sites_eq_kernel)
open NonGaussian.Harmonic (Label)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : State} {k b : ℕ} {t M : ℝ} {u v : Fin k → Site}

theorem step (hν : Active ν) (ht : 0 ≤ t) (hm : 0 ≤ M)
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
    have h := hν.sites_le t x (n.mirror d ∘ x) hm (fun i j => hM _ (across n d hx i j))
    rw [sites_eq_kernel] at h
    exact h
  have he := scaled_sqrt (pow_nonneg ht (k+k))
    (show 0 ≤ Harmonic.Word.diagonal ν 0 n d P v from hν.kernel_nonneg ..)
    (show 0 ≤ Harmonic.Word.diagonal ν 0 n d P U from hν.kernel_nonneg ..)
    (diag v hv) (diag U hU)
  have hv' : Harmonic.Word.Above n d v := fun i => (by omega : d ≤ d + (b:ℤ)).trans (hv i)
  have hu' : Harmonic.Word.Above n d U := fun i => (by omega : d ≤ d + (b:ℤ)).trans (hU i)
  have h := hν.travel (j := b) (y := u) hv' hu' 0 1 P N
  have hs (x : Fin k → Site) : sites ν t x v = sites ν t v x := by
    rw [sites, sites, hν.siteMoment_symm]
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

theorem swap (hν : Active ν) (t : ℝ)
    (p : Site) (u v : Fin k → Site) :
    sites ν t (fun i => p + v i) (fun i => p + u i) = sites ν t u v := by
  have he : sites ν t u v = sites ν t v u := by rw [sites,sites,hν.siteMoment_symm]
  have hs : Sum.elim (fun i => p + v i) (fun i => p + u i) =
      fun i => p + Sum.elim v u i := by
    funext i
    cases i <;> rfl
  rw [he,sites_eq_kernel,sites_eq_kernel,hs,Harmonic.kernel,Harmonic.kernel,
    hν.value_shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel

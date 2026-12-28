module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Replace

/-! A connected estimate for every finite signed word, in the
critical magnetic unit. The saved exponent comes from the displaced
slot of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Config Point)
open Reheat (kernel profile)
open Reheat.Reconstruction.Join (negative)
open scoped Topology

variable {n : ℕ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {T : ℕ → ℝ} {t d C Δ : ℝ} {P Q : FieldLaw 2}
    {X : Config 2 n} {y z : Point 2}

def allowance (l : Fin n → Bool) (C : ℝ) : ℝ :=
  (negative l).card * (2^n * Component.wickCost n C * C)

theorem residue_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C)
    (hrate : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (l : Fin n → Bool) (hd : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j))
    (hy : ∀ i, 1 ≤ dist (X i) y) (hz : ∀ i, 1 ≤ dist (X i) z) :
    d ^ (Δ*n) * residueLimit P l X y z ≤ d ^ Δ * allowance l C := by
  rw [residueLimit,Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => d ^ Δ * (2^n * Component.wickCost n C) * C)
    fun i _ => ?_).trans_eq ?_
  · have hnorm : 1 ≤ ‖X i - y‖ := by rw [← dist_eq_norm]; exact hy i
    have hne := norm_pos_iff.mp (zero_lt_one.trans_le hnorm)
    have hpos : 0 < kernel P (X i - y) := by
      rw [Reheat.kernel_radial hν hS hp h hT ht hrate _ hne]
      exact hg.positive _ (Collision.radius_pos hne)
    have hu : kernel P (X i - y) ≤ C := by
      simpa only [Real.one_rpow,one_mul] using hc _ hne 1 1 ⟨zero_lt_one,le_rfl⟩
        ⟨zero_lt_one,le_rfl⟩ hnorm hnorm
    have hw := Component.wickCost_pos n C
    rw [← mul_assoc]
    exact mul_le_mul (replaced_bound hν hS hp h hT ht hC hc l hd hsep hz i) hu
      hpos.le (by have := hd.1; positivity)
  rw [Finset.sum_const,nsmul_eq_mul,allowance]
  ring

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C)
    (hrate : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (l : Fin n → Bool) (hd : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j))
    (hy : ∀ i, 1 ≤ dist (X i) y) (hz : ∀ i, 1 ≤ dist (X i) z) (hyz : y ≠ z) :
    0 ≤ connected P l X y z ∧
    d ^ (Δ*n) * connected P l X y z ≤ d ^ Δ * allowance l C := by
  have hi : Function.Injective X := by
    intro i j hij
    by_contra hn
    exact (hd.1.trans_le (hsep i j hn)).ne' (dist_eq_zero.mpr hij)
  obtain ⟨hn,hu⟩ := connected_le hν hS hp h hT ht l hi
    (fun j => (dist_pos.mp (zero_lt_one.trans_le (hy j))).symm)
    (fun j => (dist_pos.mp (zero_lt_one.trans_le (hz j))).symm) hyz
  refine ⟨hn,(mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hd.1.le _)).trans ?_⟩
  rw [← mul_div_assoc,mul_add]
  have ha := residue_bound hν hS hp h hT ht hC hc hrate hg l hd hsep hy hz
  have hb := residue_bound hν hS hp h hT ht hC hc hrate hg l hd hsep hz hy
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

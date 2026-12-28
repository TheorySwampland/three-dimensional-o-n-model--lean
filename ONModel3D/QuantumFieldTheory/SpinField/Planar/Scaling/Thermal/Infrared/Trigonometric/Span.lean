module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Polar.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Series

/-! Convert a finite cosine series into a zonal polynomial of the
same degree. The outer Fourier weight is positive at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric

open Real Finset

def span (N : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ c : ℕ → ℝ, ∀ t, f t = ∑ i ∈ range (N+1), c i * Crossing.zonal i t}
  zero_mem' := ⟨fun _ => 0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨fun i => a i + b i,fun t => by simp only [Pi.add_apply,ha,hb,add_mul,sum_add_distrib]⟩
  smul_mem' := by
    rintro c f ⟨a,ha⟩
    exact ⟨fun i => c*a i,fun t => by simp only [Pi.smul_apply,smul_eq_mul,ha,mul_sum,mul_assoc]⟩

def waveCos (n : ℕ) (t : ℝ) := cos (n*t)

def order (n i : ℕ) : ℕ := ((n:ℤ) - 2*i).natAbs

def weight (n i : ℕ) : ℝ := (i.centralBinom:ℝ) * ((n-i).centralBinom:ℝ)

theorem weight_pos (n i : ℕ) : 0 < weight n i :=
  mul_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos _)) (Nat.cast_pos.mpr (Nat.centralBinom_pos _))

theorem multiply (n : ℕ) :
    ((4:ℝ)^n) • Crossing.zonal n = ∑ i ∈ range (n+1), weight n i • waveCos (order n i) := by
  funext t
  simp only [Pi.smul_apply,smul_eq_mul,← Crossing.angular_cos,Crossing.angular,
    mul_inv_cancel_left₀ (show (4:ℝ)^n ≠ 0 by positivity),Finset.sum_apply]
  refine sum_congr rfl fun i _ => congrArg (weight n i * ·) ?_
  rw [waveCos,order,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_natCast]
  rcases le_total 0 ((n:ℝ) - 2*i) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_mul,cos_neg]

variable {N n : ℕ} {f : ℝ → ℝ}

theorem zonal_mem (hn : n ≤ N) : Crossing.zonal n ∈ span N := by
  refine ⟨fun i => if i = n then 1 else 0,fun t => ?_⟩
  simp [ite_mul,mem_range.mpr (Nat.lt_succ_of_le hn)]

theorem cosine_mem (hn : n ≤ N) : waveCos n ∈ span N := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let s := (range (n+1)).filter (fun i => order n i = n)
    let r := (range (n+1)).filter (fun i => ¬ order n i = n)
    have hs : 0 ∈ s := Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos n),by simp [order]⟩
    have hp : 0 < ∑ i ∈ s, weight n i :=
      Finset.sum_pos (fun i _ => weight_pos n i) ⟨0,hs⟩
    have hu : ∑ i ∈ r, weight n i • waveCos (order n i) ∈ span N := by
      refine Submodule.sum_mem _ fun i hi => (span N).smul_mem _ ?_
      obtain ⟨hi,hne⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hi
      unfold order at hne ⊢
      have hl : ((n:ℤ)-2*i).natAbs < n := by omega
      exact ih _ hl (le_trans hl.le hn)
    have he : ((4:ℝ)^n) • Crossing.zonal n - ∑ i ∈ r, weight n i • waveCos (order n i) =
        (∑ i ∈ s, weight n i) • waveCos n := by
      rw [multiply,← sum_filter_add_sum_filter_not _ (fun i => order n i = n),add_sub_cancel_right,
        sum_smul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    have hm := (span N).sub_mem ((span N).smul_mem ((4:ℝ)^n) (zonal_mem hn)) hu
    rw [he] at hm
    simpa only [inv_smul_smul₀ hp.ne'] using (span N).smul_mem (∑ i ∈ s, weight n i)⁻¹ hm

theorem finite_zonal (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (he : ∀ t, f (-t) = f t)
    (hz : ∀ n : ℕ, N < n → (∫ t in (0:ℝ)..2*π, cos (n*t) * f t) = 0 ∧
      (∫ t in (0:ℝ)..2*π, sin (n*t) * f t) = 0) :
    ∃ c : ℕ → ℝ, ∀ t, f t = ∑ i ∈ range (N+1), c i * Crossing.zonal i t := by
  obtain ⟨a,ha⟩ := series hf hp he N hz
  have hm : f = ∑ n ∈ Finset.Icc (-(N:ℤ)) N, a n • waveCos n.natAbs := by
    funext t
    rw [ha,Finset.sum_apply]
    rfl
  change f ∈ span N
  rw [hm]
  refine Submodule.sum_mem _ fun n hn => (span N).smul_mem _ (cosine_mem ?_)
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric
end

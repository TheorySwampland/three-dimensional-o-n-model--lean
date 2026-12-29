module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Iteration

/-! A fixed loss per annulus pair yields any prescribed inverse power
after choosing the pressure tolerance and the number of pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Power

open Filter Set
open scoped Topology

theorem choose (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, (q:ℝ) ≤ R → ∃ n : ℕ,
      ((1024^n*q : ℕ) : ℝ) ≤ R ∧ Shell.loss (1+ε)^n ≤ (C / R^m)^2 := by
  classical
  have hc : Continuous (fun e : ℝ => Shell.loss (1+e)) := by
    unfold Shell.loss
    fun_prop
  have h₀ : Shell.loss (1+(0:ℝ)) < (((1024:ℝ)^m)⁻¹)^2 := by
    simp only [add_zero, Shell.loss, one_pow, one_mul, sub_self]
    positivity
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, Shell.loss (1+e) ≤ (((1024:ℝ)^m)⁻¹)^2 :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds h₀)
  obtain ⟨ε,hε,hε'⟩ :=
    ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and he).exists
  refine ⟨ε,hε,fun q hq => ?_⟩
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  let C := ((1024:ℝ)*q)^m
  refine ⟨C,by positivity,fun R hR => ?_⟩
  have hR₀ := hq₀.trans_le hR
  have hex : ∃ k : ℕ, R < (1024:ℝ)^k * q := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (R/q) (by norm_num : (1:ℝ) < 1024)
    exact ⟨k,(div_lt_iff₀ hq₀).mp hk⟩
  let k := Nat.find hex
  have hk : R < (1024:ℝ)^k * q := Nat.find_spec hex
  have hk₀ : 0 < k := Nat.pos_of_ne_zero fun hn => by
    rw [hn,pow_zero,one_mul] at hk
    exact (not_lt_of_ge hR) hk
  let n := k-1
  have hn : (1024:ℝ)^n * q ≤ R :=
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt hk₀ Nat.one_pos))
  have hu : R < ((1024:ℝ)*q) * (1024:ℝ)^n := by
    rw [show k = n+1 from (Nat.sub_add_cancel hk₀).symm, pow_succ] at hk
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hk
  refine ⟨n,by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn,?_⟩
  have hp : R^m ≤ C * ((1024:ℝ)^m)^n := by
    calc
      _ ≤ (((1024:ℝ)*q) * (1024:ℝ)^n)^m := pow_le_pow_left₀ hR₀.le hu.le _
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n m]
  have hb : (((1024:ℝ)^m)⁻¹)^n ≤ C / R^m := by
    rw [inv_pow, le_div_iff₀ (pow_pos hR₀ _), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact hp
  calc
    _ ≤ ((((1024:ℝ)^m)⁻¹)^2)^n :=
      pow_le_pow_left₀ (Shell.loss_nonneg (lt_add_of_pos_right 1 hε)) hε' _
    _ = ((((1024:ℝ)^m)⁻¹)^n)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
    _ ≤ (C / R^m)^2 := pow_le_pow_left₀ (by positivity) hb _

theorem bound {X C R A B a b : ℝ} {m : ℕ} (hx : X^2 ≤ (C / R^m)^2 * A * B)
    (hA : A ∈ Icc (0:ℝ) (a^2)) (hB : B ∈ Icc (0:ℝ) (b^2))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 < C) (hR : 0 < R) :
    X ≤ C / R^m * a * b := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hx
    _ ≤ (C / R^m)^2 * a^2 * b^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA.2 (sq_nonneg _)) hB.2 hB.1 (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Power
end

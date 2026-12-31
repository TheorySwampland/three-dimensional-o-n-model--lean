module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading

/-! The inner wall for the compactness argument has radius the rounded
mesh width divided by 64. Fix the proportion before taking the mesh limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Filter QuantumFieldTheory.SpinField Critical
open Planar.Scaling.Thermal
open Detect (Row)
open Heated.Rigid.Truncate (high)
open Projection (State D)
open Synchronous (Reading)
open Bond (width)

variable {β ζ M : ℝ} {ν : State} {l : Filter ℕ}
    {r u : ℕ → ℕ} {X : ℕ → Reading}

private theorem floor_scale {t : Spacing} (ht : t.val ≤ 1) {L s m : ℕ} (hs : 1 ≤ s)
    (hL : 64 ≤ t.val * L) (h : L*s ≤ m) :
    let n := ⌊t.val*(m:ℝ)⌋₊/64
    s ≤ n ∧ (n:ℝ) ≤ width 1 m ∧ (m:ℝ) ≤ 128/t.val * n := by
  have ht' : 0 < t.val := t.property
  let n := ⌊t.val*(m:ℝ)⌋₊/64
  have h₁ : s ≤ n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (s:ℝ)]
    refine (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) ht'.le
  have h₂ : 64 * (n:ℝ) ≤ m := by
    have hv : 64*n ≤ ⌊t.val*(m:ℝ)⌋₊ := Nat.mul_div_le _ _
    have he : 64 * (n:ℝ) ≤ (⌊t.val*(m:ℝ)⌋₊:ℝ) := by exact_mod_cast hv
    exact he.trans ((Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ht))
  have h₃ : t.val * (m:ℝ) < 128 * (n:ℝ) := by
    have ha : ⌊t.val*(m:ℝ)⌋₊ < 64*(n+1) := by dsimp [n]; omega
    have hb : (⌊t.val*(m:ℝ)⌋₊:ℝ)+1 ≤ 128 * (n:ℝ) := by
      exact_mod_cast (by omega : ⌊t.val*(m:ℝ)⌋₊ + 1 ≤ 128*n)
    exact (Nat.lt_floor_add_one _).trans_le hb
  refine ⟨h₁,?_,?_⟩
  · change (n:ℝ) ≤ 1 * m / 4
    linarith only [h₂,Nat.cast_nonneg (α := ℝ) n]
  · change (m:ℝ) ≤ 128/t.val * n
    rw [div_mul_eq_mul_div, le_div_iff₀ ht',mul_comm]
    exact h₃.le

theorem width_bound (hν : Row β ν) (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) (hM : 0 < M)
    (late : Tendsto r l atTop) (small : ∀ L : ℕ, ∀ᶠ i in l, L*r i ≤ u i)
    (localize : ∀ᶠ i in l, DependsOn (X i) (box (r i) : Set Site))
    (init : ∀ᶠ i in l, (r i:ℝ)^ζ * high β 128 (X i) (r i) ≤
      M * ((u i:ℝ)^ζ * D ν (X i) (width 1 (u i))))
    (history : ∀ᶠ i in l, ∀ x : ℝ, (r i:ℝ) ≤ x → x ≤ width 1 (u i) →
      x^ζ * D ν (X i) x ≤ M * ((u i:ℝ)^ζ * D ν (X i) (width 1 (u i)))) :
    ∀ t : Spacing, t.val ≤ 1 → ∃ K > (0:ℝ), ∀ᶠ i in l,
      high β 6 (X i) (⌊t.val * (u i:ℝ)⌋₊/64) ≤ K * D ν (X i) (width 1 (u i)) := by
  intro t ht
  have ht' : 0 < t.val := t.property
  obtain ⟨L,hL⟩ := exists_nat_gt (64/t.val)
  have hL' : 64 ≤ t.val * L := (div_le_iff₀' ht').mp hL.le
  obtain ⟨s₀,C,hC,hc⟩ := ball 128 6 le_rfl (by decide) (by decide) hζ hζ'
  refine ⟨C*M*(128/t.val)^ζ,by positivity,?_⟩
  filter_upwards [late.eventually (eventually_ge_atTop s₀),late.eventually (eventually_ge_atTop 1),
    small L,localize,init,history] with i hi hs hu hx hinit hh
  let n := ⌊t.val*(u i:ℝ)⌋₊/64
  obtain ⟨h₁,h₂,h₃⟩ := floor_scale ht hs hL' hu
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hs.trans h₁)
  have hD : 0 ≤ D ν (X i) (width 1 (u i)) := norm_nonneg _
  have he := hc hν hi hs h₁ (by positivity) hx hinit fun x hr hr' => hh x hr (hr'.trans h₂)
  have ha := Real.rpow_le_rpow (Nat.cast_nonneg _) h₃ hζ
  rw [Real.mul_rpow (by positivity) hn.le] at ha
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hn ζ)
  exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha hD) hM.le) hC.le).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

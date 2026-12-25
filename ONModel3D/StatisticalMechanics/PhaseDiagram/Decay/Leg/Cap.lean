module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Six
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Exist

/-! The second charge on a positive part of the inner shell, the first line of
reconnect/backward.md (5) as far as the choice of the inner sites uses it. The sites lie
in a cube around one point of the first axis, where the value on the axis suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open Filter MeasureTheory
open Growth hiding Exchange
open Tensor (point)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem cap_lower (h : BoundaryState β ν) (hij : i ≠ j) (hr : Chain.Regular i j ν) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : ∃ e s : ℝ, 0 < e ∧ 0 < s ∧ ∀ᶠ m : ℕ in atTop,
      ∃ S ⊆ Backward.shell a b (2 ^ m), s * ((2 ^ m : ℕ) : ℝ) ^ 3 ≤ (S.card : ℝ) ∧
        ∀ y ∈ S, e * double i j ν (2 ^ m) ^ 2 ≤ charge i j 2 ν y := by
  have p := profile h hij
  obtain ⟨C₀,r₀,hrec⟩ := hr (5/4) (by norm_num)
  let t := (a + b) / 2
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨Λ,hΛ⟩ := exists_nat_ge (max (1024 / t) t)
  have hΛ₁ : 1024 ≤ Λ * t := (div_le_iff₀ ht).mp ((le_max_left _ _).trans hΛ)
  have hΛ₂ : t ≤ Λ := (le_max_right _ _).trans hΛ
  obtain ⟨K,r₁,hK,-,hc⟩ := record_comparable h hij (by norm_num : (0:ℝ) ≤ 5/4) C₀ Λ
  obtain ⟨ε,hε,hn⟩ := p.double_near (K ^ 4)
  let η := min (ε * t / 2) ((b - a) / 8)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (max (512 / t) (8 / (b - a)))
  refine ⟨1 / (2 * K ^ 2),η ^ 3,by positivity,by positivity,
    eventually_atTop.mpr ⟨max r₀ (max r₁ n₀),fun m hm => ?_⟩⟩
  let R := 2 ^ m
  have hmR : max r₀ (max r₁ n₀) ≤ R := hm.trans Nat.lt_two_pow_self.le
  have hR₀ : r₀ ≤ R := (le_max_left _ _).trans hmR
  have hR₁ : r₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hmR
  have hR₂ : max (512 / t) (8 / (b - a)) ≤ R :=
    hn₀.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hmR)
  have hR : 0 < R := by unfold R; positivity
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hR₃ : 512 ≤ t * R := by
    have := (div_le_iff₀ ht).mp ((le_max_left _ _).trans hR₂); linarith
  have hR₄ : 8 ≤ (b - a) * R := by
    have := (div_le_iff₀ (sub_pos.mpr hab)).mp ((le_max_right _ _).trans hR₂); linarith
  let q := ⌊t * R⌋₊
  have hq₁ : (q:ℝ) ≤ t * R := Nat.floor_le (by positivity)
  have hq₂ : t * R < q + 1 := Nat.lt_floor_add_one _
  have hq₃ : 512 ≤ q := Nat.le_floor (by exact_mod_cast hR₃)
  have hq₃' : (512:ℝ) ≤ q := by exact_mod_cast hq₃
  -- both amplitudes at the axis point
  have hqR : q ≤ Λ * R := by
    have : (q:ℝ) ≤ Λ * R := hq₁.trans (mul_le_mul_of_nonneg_right hΛ₂ hR'.le)
    exact_mod_cast this
  have hRq : R ≤ Λ * (q / 256) := by
    have h₁ : (q:ℝ) ≤ 512 * (q / 256 : ℕ) := by exact_mod_cast (by omega : q ≤ 512 * (q / 256))
    have h₂ : t * R ≤ t * (Λ * (q / 256 : ℕ)) := by
      have h₃ : (0:ℝ) ≤ (q / 256 : ℕ) := Nat.cast_nonneg _
      nlinarith
    have h₃ : (R:ℝ) ≤ Λ * (q / 256 : ℕ) := le_of_mul_le_mul_left h₂ ht
    exact_mod_cast h₃
  have c₁ := (hc R hR₁ (hrec R hR₀) (q / 256) hRq ((Nat.div_le_self _ _).trans hqR)).2.2.1
  have c₂ := (hc R hR₁ (hrec R hR₀) q (hRq.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)))
    hqR).2.2.2
  have hb := p.double_pos R
  have hbq := p.double_pos q
  have hratio : double i j ν (q / 256) ^ 2 ≤ K ^ 4 * double i j ν q ^ 2 := by
    calc _ ≤ (K * (K * double i j ν q)) ^ 2 := pow_le_pow_left₀ (p.double_pos _).le
          (c₁.trans (mul_le_mul_of_nonneg_left c₂ (by linarith))) 2
      _ = _ := by ring
  let δ := ⌊η * R⌋₊
  have hδ : (δ:ℝ) ≤ η * R := Nat.floor_le (by positivity)
  have hnorm : ‖point R (axis q)‖ * R = q := by
    rw [mul_comm,← Frame.point_scale hR,Frame.point_axis]
  refine ⟨cube (axis q) δ,fun y hy => ?_,?_,fun y hy => ?_⟩
  · have hy' : (radius (y - axis q) : ℝ) ≤ δ := by exact_mod_cast mem_cube.mp hy
    have h₁ := Chain.norm_point_radius hR (y - axis q)
    have h₂ := Chain.norm_point_radius hR (axis q - y)
    rw [radius_comm] at h₂
    have h₃ := Combine.norm_point_add (R := R) (axis q) (y - axis q)
    have h₄ := Combine.norm_point_add (R := R) y (axis q - y)
    rw [add_sub_cancel] at h₃ h₄
    have h₅ := mul_le_mul_of_nonneg_right h₃ hR'.le
    have h₆ := mul_le_mul_of_nonneg_right h₄ hR'.le
    have h₇ : η * R ≤ (b - a) / 8 * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR'.le
    have hbound : a * R ≤ ‖point R y‖ * R ∧ ‖point R y‖ * R ≤ b * R := by
      unfold t at hq₁ hq₂
      constructor <;> nlinarith
    have h₈ := le_of_mul_le_mul_right hbound.1 hR'
    have h₉ := le_of_mul_le_mul_right hbound.2 hR'
    classical
    refine Finset.mem_filter.mpr ⟨?_,h₈,h₉⟩
    rw [← QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le]
    have h₁₀ : (radius y : ℝ) ≤ ⌈b⌉₊ * R := (Tensor.radius_le_norm hR y).trans
      (mul_le_mul_of_nonneg_right (h₉.trans (Nat.le_ceil b)) hR'.le)
    exact_mod_cast h₁₀
  · rw [card_cube]
    push_cast
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have := Nat.lt_floor_add_one (η * R)
    have h₀ : (0:ℝ) ≤ δ := Nat.cast_nonneg _
    change η * R < δ + 1 at this
    have hRc : (R:ℝ) = 2 ^ m := by
      unfold R
      push_cast
      rfl
    rw [← hRc]
    linarith
  · have hy' : (radius (y - axis q) : ℝ) ≤ δ := by exact_mod_cast mem_cube.mp hy
    have h₁ := hn q (y - axis q) (by omega) hratio (by
      have h₂ : η * R ≤ ε * t / 2 * R := mul_le_mul_of_nonneg_right (min_le_left _ _) hR'.le
      nlinarith)
    rw [add_sub_cancel] at h₁
    refine le_trans ?_ h₁
    have h₂ := pow_le_pow_left₀ hb.le c₂ 2
    rw [mul_pow] at h₂
    have hK' : 0 < K ^ 2 := by positivity
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) two_pos]
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end

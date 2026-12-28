module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Bound

/-! A maximum of the physical single-root prices forces the
corresponding backward susceptibility estimate. This applies
also to records with any extra power up to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal.Length
open Critical (slidingConstant)
open Weak.Choose (width)
open Jump (premium premium_pos coverPrice)

variable {δ : ℝ} {l L B s t : ℕ}

structure Record (l s : ℕ) (δ : ℝ) : Prop where
  pos : 1 ≤ s
  high : 1 < price l s
  before : ∀ t : ℕ, 1 ≤ t → t ≤ s → price l t ≤ ((t:ℝ)/s)^δ * price l s

theorem find_record (l : ℕ) (hδ : 0 ≤ δ)
    (h : ∀ K : ℝ, ∃ t : ℕ, 1 ≤ t ∧ K * (t:ℝ)^δ < price l t)
    (M : ℝ) : ∃ s : ℕ, Record l s δ ∧ M * (s:ℝ)^δ < price l s := by
  obtain ⟨n,hn,h₀⟩ := h (max M 1)
  let f (t : ℕ) := price l t / (t:ℝ)^δ
  obtain ⟨s,hs,hbest⟩ := Finset.exists_max_image (Finset.Icc 1 n) f
    ⟨n,Finset.mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp hs
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hs₀
  have h₁ : max M 1 < f s := ((lt_div_iff₀ (by positivity : 0 < (n:ℝ)^δ)).mpr h₀).trans_le
    (hbest n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))
  have h₂ := (lt_div_iff₀ (by positivity : 0 < (s:ℝ)^δ)).mp h₁
  have h₃ : 1 ≤ (s:ℝ)^δ := Real.one_le_rpow (Nat.one_le_cast.mpr hs₀) hδ
  refine ⟨s,⟨hs₀,(one_le_mul_of_one_le_of_one_le (le_max_right ..) h₃).trans_lt h₂,?_⟩,
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans_lt h₂⟩
  intro t ht hts
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have he := hbest t (Finset.mem_Icc.mpr ⟨ht,hts.trans hs₁⟩)
  rw [Real.div_rpow ht'.le hq.le]
  exact ((div_le_iff₀ (by positivity : 0 < (t:ℝ)^δ)).mp he).trans_eq
    (by unfold f; ring)

theorem arbitrarily_high {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l) (h : ¬ RowEstimate ν)
    (M : ℝ) : ∃ s : ℕ, Record l s 0 ∧ M < price l s := by
  have hu : ∀ K : ℝ, ∃ t : ℕ, 1 ≤ t ∧ K * (t:ℝ)^(0:ℝ) < price l t := by
    intro K
    by_contra! he
    exact h (price_controls (K := K) hν hl (fun t ht => by simpa using he t ht))
  simpa only [Real.rpow_zero,mul_one] using find_record l le_rfl hu M

theorem grid_bound (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s) :
    price l s ≤ max 1 (coverPrice L betaChi (2*price l t) s t) := by
  have h₀ : 1 ≤ l := by omega
  have h₁ := price_ge h₀ t
  refine price_le ?_
  filter_upwards [twice h₀ t, Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (2*(4*s)))] with P htest hP
  exact cover ht hL hl hl' hw hB hC hb (by positivity) hP htest

private theorem long (hr : Record l s δ) (ht : 1 ≤ t) (hs : t ≤ s)
    (hg : price l s ≤ max 1 (coverPrice L betaChi (2*price l t) s t)) :
    X betaChi t ≤ (686 * premium L) * ((t:ℝ)/s)^(1+δ) * X betaChi s := by
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hr.pos
  have hv := positive hb t
  have hw := positive hb s
  have hh := premium_pos L
  have hh' := zero_lt_one.trans hr.high
  have h₀ := (le_max_iff.mp hg).resolve_left hr.high.not_ge
  rw [coverPrice] at h₀
  rw [Real.rpow_add (div_pos hp hq),Real.rpow_one]
  apply le_of_mul_le_mul_right _ hh'
  rw [mul_comm (X betaChi t)]
  refine (mul_le_mul_of_nonneg_right h₀ hv.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr.before t ht hs) zero_le_two) (by positivity)) hv.le).trans_eq ?_
  field_simp
  ring

theorem regular (hl : 4 ≤ l) :
    ∃ C ≥ (1:ℝ), ∀ δ : ℝ, δ ≤ 1 → ∀ s : ℕ, Record l s δ →
      Charge.Regular (X betaChi) (1+δ) C s := by
  obtain ⟨B,hB,hC⟩ := Weak.Lower.exists_ratio
  let L := l + 2
  let D := max B (width L)
  have hd : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr ((by omega : 1 ≤ B).trans (le_max_left ..))
  refine ⟨max ((D:ℝ)^2) (686 * premium L), (one_le_pow₀ hd).trans (le_max_left ..),?_⟩
  intro δ hδ s hr t ht hs
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hr.pos
  have hx := positive hb s
  by_cases he : D*t ≤ s
  · have hg := grid_bound ht (by unfold L; omega : 6 ≤ L) hl (by unfold L; omega)
      ((Nat.mul_le_mul_right _ (le_max_right ..)).trans he) hB hC
      ((Nat.mul_le_mul_right _ (le_max_left ..)).trans he)
    exact (long hr ht hs hg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hx.le)
  have h₁ : 1 ≤ (D:ℝ) * ((t:ℝ)/s) := by
    rw [← mul_div_assoc,one_le_div hq]
    exact_mod_cast le_of_not_ge he
  have h₂ : ((t:ℝ)/s)^2 ≤ ((t:ℝ)/s)^(1+δ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hp hq) ((div_le_one hq).mpr (Nat.cast_le.mpr hs)) (show 1+δ ≤ 2 by linarith)
  refine (Scaling.Thermal.Length.mono hb hs).trans (le_mul_of_one_le_left hx.le ?_)
  refine (one_le_pow₀ h₁ (n := 2)).trans ?_
  rw [mul_pow]
  exact mul_le_mul (le_max_left ..) h₂ (by positivity) ((sq_nonneg _).trans (le_max_left ..))

theorem Record.frequent (h : Record l s δ) (hl : 1 ≤ l) :
    ∃ᶠ P : Side in atTop, Witness P l s ((price l s+1)/2) ∧
      ∀ t ∈ Finset.Icc 1 s, Uniform P (2 * (((t:ℝ)/s)^δ * price l s)) l t := by
  refine (half_witness hl h.high).and_eventually ((eventually_all_finset _).mpr ?_)
  intro t ht
  have h₀ := Finset.mem_Icc.mp ht
  exact (twice hl t).mono fun _ hu => hu.mono
    (mul_le_mul_of_nonneg_left (h.before t h₀.1 h₀.2) zero_le_two)

theorem failure {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l) (h : ¬ RowEstimate ν) :
    ∃ C ≥ (1:ℝ), ∀ N : ℕ, ∀ A : ℝ, ∃ s : ℕ, N < s ∧ A < price l s ∧
      Charge.Regular (X betaChi) 1 C s ∧
      ∃ᶠ P : Side in atTop, Witness P l s ((price l s+1)/2) ∧
        ∀ t ∈ Finset.Icc 1 s, Uniform P (2 * price l s) l t := by
  obtain ⟨C,hC,hreg⟩ := regular hl
  refine ⟨C,hC,fun N A => ?_⟩
  have h₀ : 1 ≤ l := by omega
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  obtain ⟨s,hs,h₁⟩ := arbitrarily_high hν hl h (max A (343 * X betaChi N))
  have h₂ : N < s := by
    by_contra! hn
    exact (price_upper h₀ hs.pos).not_gt (max_lt hs.high
      ((mul_le_mul_of_nonneg_left (Scaling.Thermal.Length.mono hb hn)
        (by norm_num : (0:ℝ) ≤ 343)).trans_lt ((le_max_right ..).trans_lt h₁)))
  refine ⟨s,h₂,(le_max_left ..).trans_lt h₁,?_,?_⟩
  · simpa only [add_zero] using hreg 0 zero_le_one _ hs
  simpa only [Real.rpow_zero,one_mul] using hs.frequent h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Cells

/-! A mark near the actual terminal site. The window of this mark moves with the terminal site, and a finite partition replaces it by fixed windows up to the oscillation of the moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

namespace Medium
variable (M : Medium) {σ : M.I → ℝ≥0∞} {A B : List (M.I → ℝ≥0∞)} {Ψ h : Space → ℝ}
  {s ρ₀ ρ δ d ω : ℝ} {T : Finset Space} {χ : Space → Space → ℝ}

/-- The window Ψ read as a clock around the site b. -/
def tag (Ψ : Space → ℝ) (b : M.I) : M.I → ℝ≥0∞ :=
  fun y => ENNReal.ofReal (Ψ (M.place y - M.place b) / (M.volume * M.time))

/-- A kernel read between a mark in the moving window and the terminal window. -/
def moving (Ψ h : Space → ℝ) (K : M.I → M.I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b, ∑ y, M.raw h b * M.tag Ψ b y * K y b

/-- A kernel read between two fixed windows. -/
def fixed (w f : Space → ℝ) (K : M.I → M.I → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b, ∑ y, M.raw f b * M.mark w y * K y b

/-- The ordered reading with one mark around the actual terminal site between A and B. -/
def pin (σ : M.I → ℝ≥0∞) (A : List (M.I → ℝ≥0∞)) (Ψ : Space → ℝ) (B : List (M.I → ℝ≥0∞))
    (h : Space → ℝ) : ℝ≥0∞ :=
  ∑ b, M.raw h b * load M.graph σ (A ++ M.tag Ψ b :: B) (Pi.single b 1) M.q

/-- The kernel of one free mark and one free terminal site. -/
def link (σ : M.I → ℝ≥0∞) (A B : List (M.I → ℝ≥0∞)) (y b : M.I) : ℝ≥0∞ :=
  load M.graph σ (A ++ Pi.single y 1 :: B) (Pi.single b 1) M.q

theorem pin_link (Ψ h : Space → ℝ) : M.pin σ A Ψ B h = M.moving Ψ h (M.link σ A B) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [load_middle,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => (mul_assoc ..).symm

theorem tell_link (w f : Space → ℝ) :
    M.tell σ (A ++ M.mark w :: B) f = M.fixed w f (M.link σ A B) := by
  rw [tell,load_end]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [load_middle,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => (mul_assoc ..).symm

theorem raw_mark (hw : ∀ x, 0 ≤ h x) (w : Space → ℝ) (b y : M.I) : M.raw h b * M.mark w y =
    ENNReal.ofReal (h (M.place b) * w (M.place y) / (M.volume * M.time)) := by
  rw [raw,mark,← ENNReal.ofReal_mul (hw _),mul_div_assoc]

/-- The moving window is a finite sum of fixed windows, for every kernel. -/
theorem moving_cells (hh : Window h ρ₀) (hΨ : Window Ψ δ) (hs : ρ₀ + δ ≤ s) (hρ : s < ρ)
    (hχ : ∀ p ∈ T, Window (χ p) ρ) (hc : ∀ x, ∑ p ∈ T, χ p x = cut s ρ x)
    (hd : ∀ p ∈ T, ∀ x, χ p x ≠ 0 → ‖x-p‖ < d) (hω : 0 ≤ ω)
    (ho : ∀ x y, ‖x-y‖ < d → |Ψ x - Ψ y| ≤ ω) (K : M.I → M.I → ℝ≥0∞) :
    M.moving Ψ h K ≤ ∑ p ∈ T, M.fixed (χ p) (fun b => h b * Ψ (p-b)) K +
        ENNReal.ofReal ω * M.fixed (cut s ρ) h K ∧
      ∑ p ∈ T, M.fixed (χ p) (fun b => h b * Ψ (p-b)) K ≤ M.moving Ψ h K +
        ENNReal.ofReal ω * M.fixed (cut s ρ) h K := by
  have hm : 0 < M.volume * M.time := mul_pos M.volume_pos M.time_pos
  have hk (p : Space) (x : Space) : 0 ≤ h x * Ψ (p-x) := mul_nonneg (hh.nonneg _) (hΨ.nonneg _)
  have hu (p : Space) (hp : p ∈ T) (b y : Space) :
      |χ p y * Ψ (y-b) - χ p y * Ψ (p-b)| ≤ χ p y * ω := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ((hχ p hp).nonneg y)]
    by_cases hz : χ p y = 0
    · simp only [hz,zero_mul,le_refl]
    · refine mul_le_mul_of_nonneg_left (ho _ _ ?_) ((hχ p hp).nonneg y)
      rw [sub_sub_sub_cancel_right]
      exact hd p hp y hz
  have hv (b y : Space) : |cut s ρ y * Ψ (y-b) - ∑ p ∈ T, χ p y * Ψ (p-b)| ≤ cut s ρ y * ω := by
    rw [← hc y,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hu p hp b y)
  have hsum : ∑ p ∈ T, M.fixed (χ p) (fun b => h b * Ψ (p-b)) K =
      ∑ b, ∑ y, (∑ p ∈ T, M.raw (fun b => h b * Ψ (p-b)) b * M.mark (χ p) y) * K y b := by
    simp only [fixed,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hone (b y : M.I) : (∑ p ∈ T, M.raw (fun b => h b * Ψ (p-b)) b * M.mark (χ p) y) =
      ENNReal.ofReal (h (M.place b) * (∑ p ∈ T, χ p (M.place y) * Ψ (p - M.place b)) /
        (M.volume * M.time)) := by
    simp only [M.raw_mark (hk _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p hp =>
      div_nonneg (mul_nonneg (hk p _) ((hχ p hp).nonneg _)) hm.le,← Finset.sum_div,Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun p _ => by ring
  have htag (b y : M.I) : M.raw h b * M.tag Ψ b y =
      ENNReal.ofReal (h (M.place b) * Ψ (M.place y - M.place b) / (M.volume * M.time)) := by
    rw [raw,tag,← ENNReal.ofReal_mul (hh.nonneg _),mul_div_assoc]
  have hcut (b y : M.I) : h (M.place b) * Ψ (M.place y - M.place b) =
      h (M.place b) * (cut s ρ (M.place y) * Ψ (M.place y - M.place b)) := by
    by_cases hb : ρ₀ < ‖M.place b‖
    · rw [hh.outside _ hb,zero_mul,zero_mul]
    by_cases hy : δ < ‖M.place y - M.place b‖
    · rw [hΨ.outside _ hy,mul_zero,mul_zero,mul_zero]
    · rw [cut_one hρ,one_mul]
      have := norm_add_le (M.place y - M.place b) (M.place b)
      rw [sub_add_cancel] at this
      linarith only [this,not_lt.mp hb,not_lt.mp hy,hs]
  have hS (b y : M.I) : 0 ≤ ∑ p ∈ T, χ p (M.place y) * Ψ (p - M.place b) :=
    Finset.sum_nonneg fun p hp => mul_nonneg ((hχ p hp).nonneg _) (hΨ.nonneg _)
  have hC (y : M.I) := cut_nonneg s ρ (M.place y)
  rw [hsum,moving,fixed,Finset.mul_sum]
  simp only [Finset.mul_sum,← mul_assoc (ENNReal.ofReal ω)]
  simp only [← Finset.sum_add_distrib,← add_mul,hone,htag]
  constructor
  · refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => mul_le_mul_left ?_ _
    have hb := hh.nonneg (M.place b)
    rw [mul_assoc,M.raw_mark hh.nonneg,← ENNReal.ofReal_mul hω,← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg hb (hS b y)) hm.le)
      (mul_nonneg hω (div_nonneg (mul_nonneg hb (hC y)) hm.le)),mul_div_assoc',← add_div,hcut]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hm.le)
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hv (M.place b) (M.place y))).2 hb
    linarith only [this]
  · refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => mul_le_mul_left ?_ _
    have hb := hh.nonneg (M.place b)
    rw [mul_assoc,M.raw_mark hh.nonneg,← ENNReal.ofReal_mul hω,← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg hb (hΨ.nonneg _)) hm.le)
      (mul_nonneg hω (div_nonneg (mul_nonneg hb (hC y)) hm.le)),mul_div_assoc',← add_div,hcut]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hm.le)
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hv (M.place b) (M.place y))).1 hb
    linarith only [this]

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All quantitative inputs for an extension are local, apart from its
multiplicative separation error. Only that error is measured on a full
prefix. The estimated prefix itself is never assumed to have small
coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Filter Finset PowerSeries Real
open Meet.Sparse
open scoped Classical

variable {R Ω : Type*} [CommRing R] {N : RingSeminorm R} {s : Finset Ω}
    {w : Ω → ℝ} {v : Ω → Chain (PowerSeries R)} {n m d J : ℕ} {r t a : ℝ}

theorem steps (ha : 0 < a) (hl : (n : ℝ) * a ≤ 1) {f : ℕ → ℝ}
    (h : ∀ i < n, f i ≤ a^(J+1)) : ∑ i ∈ range n, f i ≤ a^J := by
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg ha.le _) hl

theorem losses (ha : 0 < a) (hl : (n : ℝ) * a ≤ 1) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hr : 0 ≤ r) (ht : r ≤ t)
    (h : ∀ i < n, ∑ x ∈ s, w x * radius N m t ((v x).defect i) ≤ a^(J+1)) :
    ∑ x ∈ s, w x * (v x).loss (radius N m r) n ≤ a^J := by
  simp only [Chain.loss, mul_sum]
  rw [sum_comm]
  refine steps ha hl (fun i hi => le_trans ?_ (h i hi))
  exact sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (monotone_radius hr ht _) (hw x hx)

theorem Rows.paid (h : Rows s w v N n m t d (√a)⁻¹) (hw : ∀ x ∈ s, 0 ≤ w x)
    (ha : 0 < a) (hc : 2^d * (((n : ℝ)+1)^(d+1) * (√a)⁻¹) * a ≤ 1) :
    (∑ x ∈ s, w x * (v x).spread N n m t ^ d) * a ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right (h.spread hw) ha.le) ?_
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) ha.le) hc

variable {ι : Type*} {l : Filter ι} {H : ι → History}
    {z : ∀ s, Path (H s)} {k B : ℕ}

/-- The step list is fixed for each pair of bases. Local comparisons may
require higher truncation orders when a better error is requested. -/
structure Reports (l : Filter ι) (scale : ι → ℝ) (H : ι → History)
    (z : ∀ s, Path (H s)) (k B : ℕ) : Prop where
  length : ∀ᶠ s in l, ((H s).length : ℝ) ≤ Meet.window scale s ^ B
  normalized : ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms,
    ((z s).source x).Normalized (H s).length ∧ ((z s).target x).Normalized (H s).length
  source : ∀ m d, ∀ᶠ s in l, Rows (H s).law.atoms (H s).law.q (z s).source
    (testNorm k (scale s)) (H s).length m (scale s)⁻¹ d (√(scale s))⁻¹
  target : ∀ d, ∀ᶠ s in l, Rows (H s).law.atoms (H s).law.p (z s).target
    realNorm (H s).length k 1 d (√(scale s))⁻¹
  firstLoss : ∀ m A : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    ∑ x ∈ (H s).law.atoms, (H s).law.q x *
      radius (testNorm k (scale s)) m (scale s)⁻¹ (((z s).source x).defect i) ≤ scale s ^ A
  secondLoss : ∀ A : ℕ, ∀ᶠ s in l, ∀ i < (H s).length,
    ∑ x ∈ (H s).law.atoms, (H s).law.p x *
      testNorm k 1 (((z s).target x).defect i) ≤ scale s ^ A
  variation : ∀ A : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ i < (H s).length,
    ((z s).joint i).variation k m (scale s) + ((z s).prior i).variation k m (scale s) ≤ scale s ^ A

variable {scale : ι → ℝ}

theorem Reports.estimates (h : Reports l scale H z k B) (ha : Meet.PositiveScale l scale) (J : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, (z s).Estimates k m J (scale s) := by
  let d := 4*(J+1)
  have hn := log_power ha B zero_lt_one zero_lt_one
  filter_upwards [h.variation (J+1)] with m hm
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h.length,
    step_cost ha h.length d, hn, h.normalized, h.source m d, h.target d,
    h.firstLoss m (J+1), h.secondLoss (J+1), hm] with s hs hu hl hc hv h₀ h₁ h₂ h₃ h₄ h₅
  rw [rpow_one] at hv
  have hlen := (mul_le_mul_of_nonneg_right hl hs.le).trans hv
  have hr := sqrt_pos.mpr hs
  have hr' : (√(scale s))⁻¹ ≤ (scale s)⁻¹ :=
    (inv_le_inv₀ hr hs).mpr (le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_of_le_one_right hs.le hu))
  exact ⟨fun x hx => (h₀ x hx).1, fun x hx => (h₀ x hx).2,
    h₁.paid (H s).law.right hs hc, h₂.paid (H s).law.left hs hc,
    losses hs hlen (H s).law.right (inv_nonneg.mpr hr.le) hr' h₃,
    losses hs hlen (H s).law.left hs.le hu h₄, steps hs hlen h₅⟩

/-- Full-record relative expansion from local real comparisons,
separation costs and single-step moments. -/
theorem Reports.relative (h : Reports l scale H z k B) (ha : Meet.PositiveScale l scale)
    (hs : ∀ A : ℕ, ∀ᶠ s in l, (H s).Screen (scale s ^ (1-1/4:ℝ)) (scale s^A))
    (hf : ∀ A : ℕ, ∀ᶠ s in l, (H s).Shield (scale s ^ A)) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l,
      (z s).Relative k m (scale s) (scale s ^ (1-1/4:ℝ)) (scale s ^ A) (scale s ^ A) :=
  Path.relative_along ha h.length (Meet.Sparse.precise ha h.length hs hf) (h.estimates ha) A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip

/-! The bounded rate for signed observables extends to a high moment, with
constants for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open Mesh.Grid (centered)
open Trim (clip clip_bound clip_error excess)
open Displacement.Even (Signed)

variable {a p q A B : ℝ} {k : ℕ}

def BoundedRate (q B : ℝ) (k : ℕ) : Prop :=
  ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ r : ℕ, 1 ≤ r → ∀ X : Observable, Continuous X →
    DependsOn X (box r : Set Site) → Signed X → ∀ M : ℝ, (∀ ω, |X ω| ≤ M) →
    ∀ s : ℕ, k*r ≤ s → mirror ν (centered ν X) s ≤ B * ((r:ℝ)/s)^q * M

def MomentRate (p : ℝ) (n : ℕ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ B : ℝ, 0 < B ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)),
      Row β ν →
    ∀ r : ℕ, 1 ≤ r → ∀ X : Observable, Continuous X →
    DependsOn X (box r : Set Site) → Signed X →
    (∫ ω, |X ω|^n ∂ν.toMeasure) ≤ A → ∀ s : ℕ, r ≤ s →
      mirror ν (centered ν X) s ≤ B * ((r:ℝ)/s)^p

private theorem clip_loss (ha : 0 < a) (x : ℝ) (n : ℕ) :
    (a^n)^2 * |x - clip a x|^2 ≤ |x|^(2*n+2) := by
  rw [clip_error ha.le, excess, pow_add, mul_comm 2 n, pow_mul]
  split
  · rename_i h
    rw [mul_one, mul_one]
    exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg ha.le _) (pow_le_pow_left₀ ha.le h.le n) 2)
      (pow_le_pow_left₀ (sub_nonneg.mpr h.le) (sub_le_self _ ha.le) _) (sq_nonneg _) (sq_nonneg _)
  · simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

private theorem clip_estimate (hν : Row β ν)
    (hX : IsBoundedObservable X) (ha : 0 < a)
    (hA : (∫ ω, |X ω|^(2*n+2) ∂ν.toMeasure) ≤ A) (s : ℕ) :
    mirror ν (X - clip a ∘ X) s ≤ Real.sqrt A / a^n := by
  let Y := X - clip a ∘ X
  have hY : IsBoundedObservable Y := hX.sub (Trim.bounded_clip ha.le hX.1)
  have h₁ := (bounded_pow hY 2).integrable ν
  have h₂ := (bounded_pow hX (2*n+2)).integrable ν
  have hm := integral_mono (h₁.const_mul ((a^n)^2)) h₂ (fun ω => clip_loss ha (X ω) n)
  rw [integral_const_mul] at hm
  refine (mirror_second hν hY s).trans ?_
  rw [le_div_iff₀ (pow_pos ha n), mul_comm, ← Real.sqrt_sq (pow_pos ha n).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hm.trans hA)

theorem split_rate (hν : Row β ν)
    (h : BoundedRate q B k) (ha : 0 < a)
    (hr : 1 ≤ r) (hs : r ≤ s) (hk : k*r ≤ s) (hX : Continuous X)
    (hf : DependsOn X (box r : Set Site)) (hi : Signed X)
    (hA : (∫ ω, |X ω|^(2*n+2) ∂ν.toMeasure) ≤ A) :
    mirror ν (centered ν X) s ≤ B * ((r:ℝ)/s)^q * a + Real.sqrt A / a^n := by
  let Y := clip a ∘ X
  have hc : Continuous Y := continuous_const.min (continuous_const.max hX)
  have hy : DependsOn Y (box r : Set Site) := fun _ _ e => congrArg (clip a) (hf e)
  have hy' : Signed Y :=
    ⟨fun ω => congrArg (clip a) (hi.half ω), fun ω => congrArg (clip a) (hi.conjugate ω)⟩
  have hY := IsBoundedObservable.of_continuous hc
  have hb := IsBoundedObservable.of_continuous hX
  have ht := inBox_bounded ν hY hy
  have hu : InBox ν r (X-Y) := (inBox_bounded ν hb hf).sub ht
  have hh := Displacement.add_le hν (ht.centered.enlarge hs) (hu.centered.enlarge hs)
  rw [← centered_add ν hY (hb.sub hY), add_sub_cancel] at hh
  exact hh.trans (add_le_add (h β ν hν r hr Y hc hy hy' a (fun _ => clip_bound ha.le _) s hk)
    ((centered_le hν hu hs).trans (clip_estimate hν hb ha hA s)))

private theorem second_of_high (hX : IsBoundedObservable X)
    (h : (∫ ω, |X ω|^(2*n+2) ∂ν.toMeasure) ≤ A) :
    (∫ ω, |X ω|^2 ∂ν.toMeasure) ≤ 1+A := by
  have h₁ := integrable_const (μ := ν.toMeasure) (1:ℝ)
  have h₂ := (bounded_pow hX (2*n+2)).integrable ν
  refine (integral_mono ((bounded_pow hX 2).integrable ν) (h₁.add h₂) ?_).trans ?_
  · intro ω
    change |X ω|^2 ≤ 1 + |X ω|^(2*n+2)
    rcases le_total |X ω| 1 with hh | hh
    · exact (pow_le_one₀ (abs_nonneg _) hh).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hh (by omega : 2 ≤ 2*n+2)).trans (le_add_of_nonneg_left zero_le_one)
  · rw [integral_add' h₁ h₂, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl h

private theorem clipped_rate {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hn : p ≤ (q-p)*n) (A B : ℝ) :
    B * u^q * u^(p-q) + Real.sqrt A / (u^(p-q))^n ≤ (B + Real.sqrt A)*u^p := by
  rw [mul_assoc, ← Real.rpow_add hu, show q+(p-q)=p by ring, div_eq_mul_inv,
    ← Real.rpow_mul_natCast hu.le, ← Real.rpow_neg hu.le, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu hu' (by linarith)) (Real.sqrt_nonneg _))

theorem BoundedRate.moment (h : BoundedRate q B k)
    (hB : 0 < B) (hp : 0 < p) (hp' : p < q) :
    ∃ n : ℕ, MomentRate p n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (p/(q-p))
  have hn' : p ≤ (q-p)*n := by rw [mul_comm]; exact ((div_lt_iff₀ (by linarith)).mp hn).le
  refine ⟨2*n+2, fun A hA => ⟨B+Real.sqrt A+Real.sqrt (1+A)*(k:ℝ)^p,
    by positivity, ?_⟩⟩
  intro β ν hν r hr X hX hf hi he s hs
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := div_pos hr' hs'
  have hu' : (r:ℝ)/s ≤ 1 := (div_le_one hs').mpr (by exact_mod_cast hs)
  rw [add_mul]
  by_cases hk : k*r ≤ s
  · exact (split_rate hν h (Real.rpow_pos_of_pos hu (p-q)) hr hs hk hX hf hi he).trans
      ((clipped_rate hu hu' hn' A B).trans (le_add_of_nonneg_right (by positivity)))
  · have hY := IsBoundedObservable.of_continuous hX
    have hl := ((centered_le hν (inBox_bounded ν hY hf) hs).trans (mirror_second hν hY s)).trans
      (Real.sqrt_le_sqrt (second_of_high hY he))
    refine hl.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hu.le]
    apply le_mul_of_one_le_right (Real.sqrt_nonneg _)
    apply Real.one_le_rpow _ hp.le
    rw [← mul_div_assoc, one_le_div hs']
    exact_mod_cast (le_of_not_ge hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end

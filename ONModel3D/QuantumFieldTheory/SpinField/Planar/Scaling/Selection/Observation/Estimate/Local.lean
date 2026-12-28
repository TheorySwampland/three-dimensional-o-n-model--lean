module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
import Mathlib.Tactic.Linarith

/-! The local prediction is evaluated at the actual relative scale.
Taking the exponential envelope costs exactly its exponent in the
geometric gain. No continuity of the prediction as a function of the
inverse lattice spacing is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error exponential)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {b : ℝ → ℝ} {t₀ B β ξ r κ τ η L C E : ℝ}

/-- With logarithmic shell width τ, a gain κ becomes the ratio
exp(-(κ-η)τ). For dyadic shells τ is log 2. -/
def ratio (κ η τ : ℝ) : ℝ := Real.exp (-(κ - η) * τ)

theorem ratio_lt (hκ : η < κ) (hτ : 0 < τ) : ratio κ η τ < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hκ)) hτ)

theorem local_signal (hη : 0 ≤ η) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hE : 0 ≤ E) (κ : ℝ) {s t : ℝ} {k : ℕ} (hs : t₀ ≤ s) (hd : |s - t| ≤ k * τ + L) :
    (b s + E) * Real.exp (-κ * (k * τ)) ≤
      Real.exp (η * L) * (exponential b t₀ η t + E) * ratio κ η τ ^ k := by
  have hs' : Real.exp (-η * |s - t|) * (b s + E) ≤ exponential b t₀ η t + E := by
    rw [mul_add]
    exact add_le_add (Speed.le_exponential hη hb hB t hs)
      (mul_le_of_le_one_left hE (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (abs_nonneg _))))
  have he : Real.exp (-κ * (k * τ)) ≤
      Real.exp (-η * |s - t|) * Real.exp (η * L) * ratio κ η τ ^ k := by
    rw [ratio, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd hη]
  refine (mul_le_mul_of_nonneg_left he (add_nonneg (hb s hs) hE)).trans ?_
  have hp : 0 < ratio κ η τ := Real.exp_pos _
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs' (Real.exp_pos _).le) (pow_pos hp k).le)

namespace Insertion

variable {a : Spacing} {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest} {t : ℝ}
    {T : Insertion a}

/-- The insertion error is measured by a prediction b at a nearby
scale s. The scale may vary with the site and the shell. -/
def Local (T : Insertion a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (b : ℝ → ℝ) (t₀ t κ τ L C E : ℝ) : Prop :=
  ∃ (m : Fin n → Fin 2) (W : Mask n),
    |transported ν a l f - T.paired ν l f W| ≤ C * E ∧
    ∀ x, weight ν a f x ≠ 0 → ∀ j k, k ∈ T.levels → ∀ z ∈ (T.shell k).offsets,
      ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
        |(T.shell k).r ^ 3 * (T.shell k).length * T.reading ν l W x j k z -
          (T.shell k).b z * spinMoment ν l x| ≤
          C * spinMoment ν m x * ((b s + E) * Real.exp (-κ * (k * τ)))

theorem Local.ward (h : T.Local ν l f b t₀ t κ τ L C E)
    (hν : IsFreeBoundaryState betaChi ν) (hη : 0 ≤ η) (hL : 0 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B) :
    T.Ward ν l f (ratio κ η τ) (C * Real.exp (η * L) * (exponential b t₀ η t + E))
      (C * Real.exp (η * L) * E) := by
  obtain ⟨m, W, he, hs⟩ := h
  refine ⟨m, W, he.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr (mul_nonneg hη hL))) hE), ?_⟩
  intro x hx j k hk z hz
  obtain ⟨s, hs₀, hd, hlocal⟩ := hs x hx j k hk z hz
  exact hlocal.trans ((mul_le_mul_of_nonneg_left (local_signal hη hb hB hE κ hs₀ hd)
    (mul_nonneg hC ((Mesh.input_of_free hν).positive n m x))).trans_eq (by ring))

end Insertion

theorem bound_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hβ : β ≤ 1) (hβξ : β < ξ) (hr : 0 < r)
    (h : ∀ᶠ t in atTop, ∃ T : Insertion (spacing t),
      T.Local ν i.l i.f b t₀ t κ τ L C (error ξ t ^ r) ∧
      T.Local ν (fun _ => 0) (fun _ : Fin 2 => p) b t₀ t κ τ L C (error ξ t ^ r)) :
    Speed.Bound (exponential b t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine bound_of_ward hν hS hp i (Real.exp_pos _).le (ratio_lt hκ hτ)
    (mul_nonneg hC (Real.exp_pos (η * L)).le)
    (Eventually.of_forall (Speed.exponential_nonneg hη hb hB)) hβ hβξ hr ?_
  filter_upwards [h] with t ht
  obtain ⟨T, hf, hg⟩ := ht
  have hE := (Real.rpow_pos_of_pos (Speed.error_pos ξ t) r).le
  exact ⟨T, hf.ward hν hη hL hC hE hb hB, hg.ward hν hη hL hC hE hb hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end

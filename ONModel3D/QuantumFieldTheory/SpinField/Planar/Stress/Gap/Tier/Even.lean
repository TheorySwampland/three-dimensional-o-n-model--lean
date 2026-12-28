module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Moment
public import Mathlib.Tactic.FinCases

/-! # The two integral-spin exclusions for a fixed cubic polarization -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ} {c : Part}

namespace Primary

variable (p : Primary m q W) {A : W}

/-- A coordinate mirror with a positive sign and another mirror with the
opposite sign test the same Gaussian integral with opposite orientations. -/
theorem opposite (hA : A ≠ 0) (i : Fin 3) {b : Space} (hb : Normal b)
    (hi : p.C (basis i) A = A) (hj : p.C b A = -A) : 3/2 ≤ q := by
  by_contra! hq
  have hn : 2*q < 3 + (↑(0:ℕ) : ℝ) := by norm_num; linarith
  have hp : Parity 0 (p.entry (basis i) A) := by
    intro t x
    simp [entry, hi, p.exchange]
  have hm : Parity 0 (p.entry b A) := by
    intro t x
    simp [entry, hj, p.exchange]
  have hs := (p.entry_slice (.coord i) A).moment_pos (p.entry_pos hA i) hn hp
  obtain ⟨R,hR,hr⟩ := (hs.and (eventually_gt_atTop (0:ℝ))).exists
  have hj' := (p.entry_slice hb A).moment_nonneg (sq_pos_of_pos hr) hn hm
  have he : moment (R^2) 0 b (p.entry b A) = -moment (R^2) 0 (basis i) (p.entry (basis i) A) := by
    simp [moment, entry, hi, hj, integral_neg]
  linarith

/-- Two like coordinate signs and the opposite diagonal sign give the
quadratic estimate. The common sign can be either one. -/
theorem triple (hA : A ≠ 0) {d : ℝ}
    (hi : p.C (basis 0) A = d • A) (hj : p.C (basis 1) A = d • A)
    (hd : p.C face A = (-d) • A) : 5/2 ≤ q := by
  by_contra! hq
  have hn : 2*q < 3 + (↑(2:ℕ) : ℝ) := by norm_num; linarith
  have hp {a : Space} {e : ℝ} (he : p.C a A = e • A) : Parity 2 (p.entry a A) := by
    intro t x
    rw [p.entry_parity he, neg_sq]
  have h₀ := p.entry_slice (.coord 0) A
  have hs := h₀.moment_pos (p.entry_pos hA 0) hn (hp hi)
  obtain ⟨R,hR,hr⟩ := (hs.and (eventually_gt_atTop (0:ℝ))).exists
  have h₁ := (p.entry_slice (.coord 1) A).moment_nonneg (sq_pos_of_pos hr) hn (hp hj)
  have h₂ := (p.entry_slice .diagonal A).moment_nonneg (sq_pos_of_pos hr) hn (hp hd)
  have he : p.entry (basis 1) A = p.entry (basis 0) A := by
    funext x
    rw [p.aligned_entry hj, p.aligned_entry hi]
  have hf : p.entry face A = -p.entry (basis 0) A := by
    funext x
    rw [p.aligned_entry hd, Pi.neg_apply, p.aligned_entry hi, neg_mul]
  rw [he] at h₁
  rw [hf, moment_neg] at h₂
  linarith [h₀.face_square (sq_pos_of_pos hr) (by linarith)]

end Primary

theorem Target.scalar (h : Target c 0 q) : 5/2 ≤ q := by
  obtain ⟨W,_,_,p,A,hA⟩ := h
  exact p.triple hA.ne (d := sign c)
    ((p.scalarAction rfl _ (.coord 0) _).trans hA.first)
    ((p.scalarAction rfl _ (.coord 1) _).trans hA.second)
    ((p.scalarAction rfl _ .diagonal _).trans hA.diagonal)

theorem Target.vector (h : Target c 2 q) : 3/2 ≤ q := by
  obtain ⟨W,_,_,p,A,hA⟩ := h
  obtain ⟨R⟩ := p.vectorAction rfl
  have hv : ∃ i, R.P i A ≠ 0 := by
    by_contra! he
    exact hA.ne (by simpa only [he, add_zero] using R.decompose A)
  obtain ⟨i,hi⟩ := hv
  cases c <;> fin_cases i
  · apply p.opposite hi 0 (.coord 1)
    all_goals simp [p.C_apply, R.mirror, hA.first, hA.second, sign, R.halfTurn]
  · apply p.opposite hi 1 (.coord 0)
    all_goals simp [p.C_apply, R.mirror, hA.first, hA.second, sign, R.halfTurn]
  · apply p.opposite hi 2 (.coord 0)
    · simp [p.C_apply, R.mirror, hA.third, R.halfTurn]
    · simp [p.C_apply, R.mirror, hA.first, sign, R.halfTurn]
  · apply p.opposite hi 1 (.coord 0)
    all_goals simp [p.C_apply, R.mirror, hA.first, hA.second, sign, R.halfTurn]
  · apply p.opposite hi 0 (.coord 1)
    all_goals simp [p.C_apply, R.mirror, hA.first, hA.second, sign, R.halfTurn]
  · apply p.opposite hi 0 .diagonal
    · simp [p.C_apply, R.mirror, hA.first, sign, R.halfTurn]
    · simp [p.C_apply, R.faceMirror, hA.diagonal, sign, R.faceTurn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Radial

/-! Integrating the comparison for the squared defect on entering sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}

private theorem combine [Nonempty T] {A : Table T R N} {u b : ℝ}
    (hP : P.Valid) (hH : Continuous H) (hw : Weight hab H P j w)
    (hF : ∀ i ω, Tame (F i ω)) (hG : ∀ i ω, Tame (G i ω))
    (hf : avg H P (fun i ω σ => w i ω σ * F i ω σ ^ 2) ≤ b * Real.sqrt (avg H P w))
    (hg : avg H P (fun i ω σ => w i ω σ * G i ω σ ^ 2) ≤ b * Real.sqrt (avg H P w))
    (hle : ∀ i ω σ, A i ω σ ^ 2 ≤ 3 * F i ω σ ^ 2 + 12 * u ^ 8 + 12 * G i ω σ ^ 2) :
    avg H P (fun i ω σ => w i ω σ * A i ω σ ^ 2) ≤
      (15 * b + 12 * u ^ 8) * Real.sqrt (avg H P w) := by
  have hi (i : T) (ω : Tape T R) := (tame_sq_weight hw hF i ω).const_mul 3
  have hm (i : T) (ω : Tape T R) := (tame_weight hw i ω).const_mul (12 * u ^ 8)
  have hj (i : T) (ω : Tape T R) := (tame_sq_weight hw hG i ω).const_mul 12
  refine le_trans (avg_mono_nonneg hH hP
    (fun i ω σ => mul_nonneg (hw.nonneg i ω σ) (sq_nonneg _))
    (fun i ω => ((hi i ω).add (hm i ω)).add (hj i ω)) ?_) ?_
  · intro i ω σ
    exact (mul_le_mul_of_nonneg_left (hle i ω σ) (hw.nonneg i ω σ)).trans_eq (by ring)
  rw [avg_add P hH (fun i ω => (hi i ω).add (hm i ω)) hj, avg_add P hH hi hm,
    avg_const_mul, avg_const_mul, avg_const_mul]
  linarith only [hf, hg, mul_le_mul_of_nonneg_left (avg_le_root hw hH hP) (show 0 ≤ u ^ 8 by positivity)]

section

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

theorem Input.second (hi : Input hab H P j B) (hB : 0 ≤ B)
    (hβ : 0 < β) (hca : c ≠ a) (hcb : c ≠ b) (p : Pressure.Window β a b k u s h)
    (hP : P.Valid) (hg : bias β a b c k s h ≤ u ^ 5) (hw : Weight hab H P j w)
    (he : w ≤ entrance hab H P j) :
    avg H P (fun i ω σ => w i ω σ * z hab H P j c i ω σ ^ 2) ≤
      (15 * payment N s h B + 12 * u ^ 8) * Real.sqrt (avg H P w) := by
  have hH := Variance.continuous_dyadic β a b k s h
  have hc := continuous_radial a b c
  have hr := transfer_entry p hP hw he hc (abs_radial_le a b c)
    (hi.radial_le hB hH hP hw hca hcb)
  exact combine hP hH hw (tame_deviation hab H P j hH Sum.inr hc)
    (tame_prediction hab H P j hH Sum.inr (Compare.continuous_coordinate c))
    hr (hi.outside hB p hP hca hw he) (defect_sq hβ hab hca hcb p hg P j)

end

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end

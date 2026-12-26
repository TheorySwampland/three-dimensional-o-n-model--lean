module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Decision

/-! A rejected linear prediction is small. It pays the terminal cost,
and at a sufficiently high cutoff it also certifies a large deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open Moderate.Variance (Tame tame_look tame_const)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)
open scoped Classical

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}

open Sweep (avg_add avg_mono avg_const_mul avg_const)

variable {M U z : ℝ} {F w : Table T R N}

theorem pending_tame (hab : a ≠ b) (hH : Continuous H) (P : Plan T R) (i : Fin R)
    (x : T) (ω : Tape T R) : Tame (pending hab H P i x ω) := by
  have hp := (measurableSet_enter hab H P ω (P.atSite i x) hH).inter
    (measurableSet_accept hab H P ω (P.atSite i x) hH).compl
  have hx := (signal_X hab hH P i).tame x ω
  refine ⟨Measurable.ite hp hx.1 measurable_const, ?_⟩
  obtain ⟨C, hC⟩ := hx.2
  refine ⟨C, fun σ => ?_⟩
  unfold pending
  split
  · exact hC σ
  · simpa only [abs_zero] using (abs_nonneg _).trans (hC σ)

theorem pending_le (hab : a ≠ b) (hH : Continuous H) (hp : P.Valid) (test : P.byTwo j = false) :
    avg H P (pending hab H P j) ≤ P.lower j * avg H P (entrance hab H P j) := by
  have he := entry_weight hab hH P j
  rw [← avg_const_mul]
  apply avg_mono hH hp (pending_tame hab hH P j)
    (fun x ω => (weight_tame he x ω).const_mul (P.lower j))
  intro x ω σ
  unfold pending
  split
  · rename_i hs
    rw [entrance, ite_eq_left hs.1, mul_one]
    exact le_of_not_ge fun h => hs.2 ((accept_X hab H test x ω σ).mpr ⟨hs.1, h⟩)
  · exact mul_nonneg (hp.2.2 j).le (he.nonneg _ _ _)

theorem entrance_mono (hab : a ≠ b) (hH : Continuous H) (hp : P.Valid) {i : Fin R}
    (hs : i.val + 1 = j.val) :
    avg H P (entrance hab H P j) ≤ avg H P (entrance hab H P i) := by
  apply avg_mono hH hp (weight_tame (entry_weight hab hH P j)) (weight_tame (entry_weight hab hH P i))
  intro x ω σ
  unfold entrance
  rw [enter_next hab H P i j hs ω σ x]
  split_ifs <;> norm_num
  tauto

theorem entrance_tail (hab : a ≠ b) (hH : Continuous H) (hp : P.Valid) {i : Fin R}
    (hs : i.val + 1 = j.val) (test : P.byTwo i = false) (hc : P.lower i ≤ z)
    (hM : 2*z ≤ M) :
    avg H P (entrance hab H P j) ≤ avg H P (tail hab H P i (dev hab H P i M) z) := by
  have hw := tail_weight hH (signal_dev hab hH P i M) z
  apply avg_mono hH hp (weight_tame (entry_weight hab hH P j)) (weight_tame hw)
  intro x ω σ
  rw [entrance]
  split
  · rename_i h
    obtain ⟨he, hn⟩ := (enter_next hab H P i j hs ω σ x).mp h
    have hx : X hab H P i x ω σ < P.lower i :=
      lt_of_not_ge fun g => hn ((accept_X hab H test x ω σ).mpr ⟨he, g⟩)
    have hd : z ≤ dev hab H P i M x ω σ := by
      unfold dev
      exact (show z ≤ -(X hab H P i x ω σ - M) by linarith).trans (neg_le_abs _)
    rw [tail, ite_eq_left hd, entrance, ite_eq_left he]
  · exact hw.nonneg _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end

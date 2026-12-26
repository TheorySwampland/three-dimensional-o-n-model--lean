module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Noise
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Raised
import Mathlib.Tactic

/-! Tangent planes of the two ordinary angular log partition functions in
a single replica. Each ordinary visit count is bounded by the local degree. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Angular Set Real

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b : ℝ} {d w : V → ℝ}

def firstSlope (u v : E → V) (J : E → ℝ) (b : ℝ) (d z : V → ℝ) (i : V) : ℝ :=
  visits u v J 0 (decode b d z) i * logRadiusSlope b (d i) (z i)

def secondSlope (u v : E → V) (J : E → ℝ) (b : ℝ) (d z : V → ℝ) (i : V) : ℝ :=
  visits u v J 0 (d - decode b d z) i * logComplementSlope b (d i) (z i)

theorem ordinary_visits_le (h : Network u v J D) (hw : w ∈ Icc 0 1) (i : V) :
    visits u v J 0 w i ≤ D ^ 2 / 2 := by
  exact (mul_le_of_le_one_left (slope_nonneg h 0 hw.1 i) (hw.2 i)).trans (slope_le h hw i)

theorem firstSlope_eq (u v : E → V) (J : E → ℝ) (hb : 0 < b) (hd : Split.Box d)
    (z : V → ℝ) (i : V) :
    firstSlope u v J b d z i = speed b (d i) (z i) * slope u v J 0 (decode b d z) i := by
  have hp := (radius_mem hb (hd.pos i) (z i)).1
  rw [firstSlope, visits, logRadiusSlope, decode_apply]
  field_simp

private theorem ordinary_tangent (h : Network u v J D) {f g : V → ℝ → ℝ}
    (hf : ∀ i, LogBound b (f i) (g i)) (z p : V → ℝ) (h₁ : ∀ i, f i (z i) ≤ 1) :
    (∑ i, ((visits u v J 0 (Linear.coord f z) i * g i (z i)) * p i -
      D ^ 2 * scale b ^ 2 * p i ^ 2)) ≤
      F u v J 0 (Linear.coord f (z + p)) - F u v J 0 (Linear.coord f z) := by
  have hx : Linear.coord f z ∈ Icc 0 1 := ⟨fun i => ((hf i).pos _).le, h₁⟩
  have hy : ∀ i, 0 < Linear.coord f (z + p) i := fun i => (hf i).pos _
  have ht := Angular.tangent h 0 hx.1 (show 0 ≤ Linear.coord f (z + p) from
    fun i => (hy i).le) (fun i hi => ((hy i).ne' hi).elim)
  refine le_trans (Finset.sum_le_sum ?_) (le_sub_iff_add_le'.mpr ht)
  intro i _
  have h₂ := mul_le_mul_of_nonneg_left ((hf i).tangent (z i) (p i))
    (visits_nonneg h 0 hx.1 i)
  have h₃ := mul_le_mul_of_nonneg_right (ordinary_visits_le h hx i)
    (by positivity : 0 ≤ scale b ^ 2 * p i ^ 2)
  simp only [Linear.coord, Pi.add_apply] at h₂ h₃ ⊢
  linarith only [h₂, h₃]

theorem first_tangent (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d) (z p : V → ℝ) :
    (∑ i, (firstSlope u v J b d z i * p i - D ^ 2 * scale b ^ 2 * p i ^ 2)) ≤
      F u v J 0 (decode b d (z + p)) - F u v J 0 (decode b d z) :=
  ordinary_tangent h (fun i => log_radius hb (hd.pos i)) z p
    (fun i => (radius_mem hb (hd.pos i) _).2.le.trans (hd.small i))

theorem second_tangent (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d) (z p : V → ℝ) :
    (∑ i, (secondSlope u v J b d z i * p i - D ^ 2 * scale b ^ 2 * p i ^ 2)) ≤
      F u v J 0 (d - decode b d (z + p)) - F u v J 0 (d - decode b d z) :=
  ordinary_tangent h (fun i => log_complement hb (hd.pos i)) z p
    (fun i => (sub_le_self _ (radius_mem hb (hd.pos i) _).1.le).trans (hd.small i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

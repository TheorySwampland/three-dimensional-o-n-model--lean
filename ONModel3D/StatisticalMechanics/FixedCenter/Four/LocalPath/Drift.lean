module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath.Motion
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Cutoff

/-! Compare the drifts by separating the changes in the original spin and center. For the amplitude lower bound exactly one endpoint of the strand is lifted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Index)
open Leaf (Side corner)
open Five.Angular (Flow)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ θ : ℝ}

theorem product_difference {a a' c c' : ℂ} (hC : 1 ≤ C) (ha : ‖a-a'‖ ≤ 8/C)
    (ha' : ‖a'‖ ≤ 1) (hc : ‖c‖ ≤ C) (hc' : ‖c-c'‖ ≤ 3) :
    ‖a * conj c - a' * conj c'‖ ≤ 16 := by
  have hh := zero_lt_one.trans_le hC
  rw [show a * conj c - a' * conj c' = (a-a') * conj c + a' * conj (c-c') by
    rw [map_sub]
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  refine (add_le_add (mul_le_mul ha hc (norm_nonneg _) (by positivity))
    (mul_le_mul ha' hc' (norm_nonneg _) zero_le_one)).trans ?_
  rw [div_mul_cancel₀ _ hh.ne']
  norm_num

theorem drift_value (G : Graph N V E) (q : Base N V E) (i : Side E) :
    G.drift q (i,true) = Spot.value G (Spot.atSide G true i) q true *
      conj (Spot.value G (Spot.atSide G false i) q true) := rfl

theorem amp_value (G : Graph N V E) (q : Base N V E) (i : Side E) :
    G.amp q true i = ‖Spot.value G (Spot.atSide G true i) q true‖ *
      ‖Spot.value G (Spot.atSide G false i) q true‖ := by
  rw [Stream.Graph.amp, drift_value, norm_mul, Complex.norm_conj]

theorem distinct (G : Graph N V E) (i : Side E) :
    Spot.atSide G true i ≠ Spot.atSide G false i := by
  simp [Spot.atSide]

variable [DecidableEq V] [DecidableEq E] (G : Graph N V E)
  {q : Base N V E} {j : Spot.Site V E} {i : Side E}

theorem drift_sub (h : Spot.Allow C δ)
    (hl : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C)
    (neg : Bool) (i : Side E) (hq : Fill.InBall C q.2 i.1) :
    ‖G.drift q (i,true) - G.drift (Spot.move G C δ θ neg j q) (i,true)‖ ≤ 16 :=
  product_difference h.one (spin_sub G h hl neg (corner G.u G.v i))
    (Trace.norm_coord_le G.axes.ab _) (center_le (q := q) h.one hq true)
    (center_sub G h hl neg hq)

theorem amp_sub (h : Spot.Allow C δ)
    (hl : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C)
    (neg : Bool) (i : Side E) (hq : Fill.InBall C q.2 i.1) :
    |G.amp q true i - G.amp (Spot.move G C δ θ neg j q) true i| ≤ 16 :=
  (abs_norm_sub_norm_le _ _).trans (drift_sub G h hl neg i hq)

variable [Fintype E]

theorem drift_off (C δ θ : ℝ) (neg : Bool) (q : Base N V E) (hi : i ∉ Spot.ends G j) :
    G.drift q (i,true) = G.drift (Spot.move G C δ θ neg j q) (i,true) := by
  obtain ⟨ha,hc⟩ := not_or.mp (mt (Spot.mem_ends G).mpr hi)
  rw [drift_value, drift_value, value_off G _ _ _ _ ha, value_off G _ _ _ _ hc]

theorem amp_off (C δ θ : ℝ) (neg : Bool) (q : Base N V E) (hi : i ∉ Spot.ends G j) :
    G.amp q true i = G.amp (Spot.move G C δ θ neg j q) true i :=
  congrArg norm (drift_off G C δ θ neg q hi)

theorem amp_keep {neg : Bool}
    (hkeep : √(1-δ) * ‖Spot.value G j q true‖ ≤
      ‖Spot.value G j (Spot.move G C δ θ neg j q) true‖)
    (hi : i ∈ Spot.ends G j) :
    √(1-δ) * G.amp q true i ≤ G.amp (Spot.move G C δ θ neg j q) true i := by
  rw [amp_value,amp_value]
  rcases (Spot.mem_ends G).mp hi with rfl | rfl
  · rw [value_off G _ _ _ _ (distinct G i).symm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hkeep (norm_nonneg _)
  rw [value_off G _ _ _ _ (distinct G i), mul_left_comm]
  exact mul_le_mul_of_nonneg_left hkeep (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath
end

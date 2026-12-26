module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Current

/-! Nonnegative weights on time differences preserve the sign of the sum
of layer correlations. No Fourier condition on the weights is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open LeeYang
open PhaseDiagram.Threshold (Side Cube)
open Susceptibility.Torus (frame)

variable {N : ℕ+} {D : ℝ}

/-- Two currents on a finite graph. -/
def corr {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (A : Frame N V E D) (f : V → ℝ) (p q : Fin N) (e d : E) : ℝ :=
  mean (A.action f) fun σ => current A p q e σ * current A p q d σ

variable {L : Side} (G : Torus.Data N D) (f : ZMod L.val → ℝ) (p q : Fin N)
  (b : ZMod L.val → ZMod L.val → ℝ)

theorem layer_expand (s t : ZMod L.val) :
    mean ((frame G L).action (fun x => f (x 0)))
        (fun σ => layer G p q b s σ * layer G p q b t σ) =
      ∑ x : Cube L with x 2 = s, ∑ y : Cube L with y 2 = t, b (x 0) (x 1) * b (y 0) (y 1) *
        corr (frame G L) (fun x => f (x 0)) p q (x,0) (y,0) := by
  let c (r : ZMod L.val) (x : Cube L) := if x 2 = r then b (x 0) (x 1) else 0
  let J (x : Cube L) := current (frame G L) p q (x,0)
  have hc (x : Cube L) : Continuous (J x) := continuous_current _ _ _ _
  have hm := Stiffness.Slab.mean_double (Probe.continuous_action (frame G L) (fun x => f (x 0)))
    (F := fun x y σ => J x σ * J y σ) (fun x y => (hc x).mul (hc y))
    (fun x y => c s x * c t y)
  refine Eq.trans (congrArg _ (funext fun σ => ?_)) (hm.trans ?_)
  · have hl (r : ZMod L.val) : layer G p q b r σ = ∑ x, c r x * J x σ := by
      simp only [layer, Finset.sum_filter, c, J, ite_mul, zero_mul]
    rw [hl, hl, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x 2 = s <;> simp [hx, c, J, corr, Finset.sum_filter, mul_ite, ite_mul]

/-- Group an arbitrary kernel on site pairs according to both layer indices. -/
theorem group_layer (ρ : ZMod L.val → ℝ) (Q : Cube L → Cube L → ℝ) :
    (∑ x, ∑ y, ρ (y 2 - x 2) * Q x y) =
      ∑ s, ∑ t, ρ (t-s) * ∑ x : Cube L with x 2 = s, ∑ y : Cube L with y 2 = t, Q x y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Cube L => x 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t x => ∑ y : Cube L with y 2 = t, ρ (t-s) * Q x y)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_fiberwise Finset.univ (fun y : Cube L => y 2)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]

theorem weighted_nonneg {ρ : ZMod L.val → ℝ} (hρ : ∀ t, 0 ≤ ρ t) :
    0 ≤ ∑ x : Cube L, ∑ y : Cube L, ρ (y 2 - x 2) *
      (b (x 0) (x 1) * b (y 0) (y 1) * corr (frame G L) (fun x => f (x 0)) p q (x,0) (y,0)) := by
  rw [group_layer]
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hρ _) ?_
  rw [← layer_expand]
  exact layer_nonneg G f p q b s t

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end

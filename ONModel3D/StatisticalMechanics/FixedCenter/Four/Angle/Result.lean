module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Result

/-! At one observation time, the retained and exceptional angular costs give the desired bound on the rotation rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle

open MeasureTheory Four.Stream
open Regime (C b R L)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W P : ℝ} {n : ℕ} {j : Fin (2*n)}

theorem bound (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hu : ∀ e, |2 * u e| ≤ 1) (hw : Word.Ready G t W)
    (he : Shift.Entropy (Ready.law G v t n) (G.law (2*n) (Ito.size (b t) n))
      (Ready.D G.β * Fintype.card V * t^2))
    (θ : ℝ) (hj : j ∈ Ito.later n) (hp : 1 ≤ P)
    (h : Spot.Compares G u (Ito.time (b t) n j.val) (1/(2*b t)) (C G.β t) P
      (Orbit.scene G θ (Ready.law G v t n) j)) :
    (∫ x, ∑ i, Rotation.rate G u (Ito.time (b t) n j.val) x i
      ∂Orbit.scene G θ (Ready.law G v t n) j) ≤
      Pay.err t * (∫ x, ∑ i, Difference.cost G u (b t) (Ito.time (b t) n j.val) x i
        ∂Orbit.scene G θ (Ready.law G v t n) j) +
      Pay.rest G.β (Ready.D G.β) W P t (Fintype.card V) (Fintype.card (Side E))
        (Tilted.gain G (fun e => 2 * u e)) := by
  have := probability r hv hn θ j
  obtain ⟨hq, hT⟩ := support r hv hn θ hj
  have hD : Shift.Entropy (Orbit.scene G θ (Ready.law G v t n) j)
      (G.snap (Ito.time (b t) n j.val)) (Ready.D G.β * t^2 * Fintype.card V) :=
    entropy r hn he θ j
  have hs := (Ito.time_mem r.time hn hj).1
  have ht := r.window.pos hs
  have hc : 1 ≤ 2 * C G.β t := by linarith only [r.center]
  have h₁ := Retained.estimate_small G u hw hD hd r.word r.time ht (hs.2.trans r.unit)
    hc r.growth (r.window.product hs) hq hT
  have h₂ := Passage.estimate G u h hp hd r.pos r.floor r.center r.time ht hq hT hu
    (short r hn hj) hD r.lambda r.count
  refine (le_abs_self _).trans (h₁.trans ?_)
  rw [add_assoc]
  exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) _) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Angle
end

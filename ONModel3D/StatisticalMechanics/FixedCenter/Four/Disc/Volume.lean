module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Planar
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The product of the two planar volume factors costs at most four.
The rotations use the volume-preserving center map for a single edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real
open scoped ENNReal

variable {δ : ℝ}

theorem rotate_volume (θ : ℝ) : MeasurePreserving (rotate θ) := by
  let e : Stream.Center Unit ≃ Bool := Equiv.punitProd Bool
  have hp := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℂ)
    (MeasurePreserving.id volume)
  exact hp.comp ((Rotation.centers_preserving θ).comp (hp.symm _))

theorem bump_volume (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (neg : Bool) :
    volume.map (bump C δ neg) ≤ (4 : ℝ≥0∞) • volume := by
  let g (p : Bool) := if p then move (1-δ) (δ*C^2) neg else move (1-δ) 0 false
  have hu : 1/2 ≤ 1-δ := by linarith
  have hm (p) : Measurable (g p) := by
    cases p
    · exact measurable_move (1-δ) 0 false
    exact measurable_move (1-δ) (δ*C^2) neg
  have hg (p) : volume.map (g p) ≤ (2:ℝ≥0∞) • volume := by
    cases p
    · exact map_move hu le_rfl false
    exact map_move hu (by positivity) neg
  have he : bump C δ neg = fun q p => g p (q p) := by
    funext q p
    cases p
    · exact (move_zero (by linarith : 0 ≤ 1-δ) _).symm
    rfl
  rw [he]
  have h := Elevate.map_pi_le (μ := fun _ : Bool => (volume : Measure ℂ)) (c := fun _ => 2)
    hm (fun _ => by simp) hg
  rw [Fintype.prod_bool, show (2:ℝ≥0∞) * 2 = 4 by norm_num] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end

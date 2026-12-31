module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shift the left curvature by six units. Both translated pairs
remain in the fixed compact core, and the inverse map to the
latitude patch retains the same Lipschitz bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real MeasureTheory Biarc
open Loop (patch)
open Tip (bends inverse inverse_lip bend)
open scoped ENNReal NNReal

def back (e c : ℝ) (p : ℝ × ℝ) := inverse e (p.1-c,p.2)

variable {e c : ℝ} {z : ℝ × ℝ}

theorem shift_core (he : e^2 = 1) (hc : |c| = 6) (hz : z ∈ patch) : pair e c z ∈ core := by
  have hh := abs_le.mp (Tip.left_bend he hz.1 hz.2)
  have hi := Tip.right_bend hz.2
  have hs := abs_le.mp hc.le
  unfold pair
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [hh.1,hs.1]
  · linarith only [hh.2,hs.2]
  · linarith only [hi.1]
  · linarith only [hi.2]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 6)).mp hc with hp|hp
  · exact le_trans (by linarith only [hh.1,hp,hi.2]) (le_abs_self _)
  exact le_trans (by linarith only [hh.2,hp,hi.1]) (neg_le_abs _)

theorem back_lip (he : e^2 = 1) (c : ℝ) : LipschitzWith 2 (back e c) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (inverse_lip he).dist_le_mul (p.1-c,p.2) (q.1-c,q.2)
  simpa only [back,Prod.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right] using h

theorem shift_average (he : e^2 = 1) (hc : |c| = 6) (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ z in patch, F (pair e c z)) ≤ (2:ℝ≥0∞)^2 * ∫⁻ p in core, F p := by
  have hs : IsClosed core := (isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le continuous_snd.abs continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs))
  have hu := back_lip he c
  have hi : patch ⊆ back e c '' core := by
    intro z hz
    refine ⟨pair e c z,shift_core he hc hz,?_⟩
    simpa only [back,pair,bends,add_sub_cancel_right] using Tip.inverse_bends he hz
  have hh := Tip.area_cover hs.measurableSet hu.lipschitzOnWith hi
  let f := fun z => F (pair e c z)
  refine (lintegral_mono' hh (le_refl f)).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (lintegral_map_le f
    (hu.continuous.measurable.aemeasurable)) bot_le).trans_eq ?_
  have h₁ (p : ℝ × ℝ) : pair e c (back e c p) = p := by
    have hv := Tip.bends_inverse he (p.1-c,p.2)
    change ((bends e (inverse e (p.1-c,p.2)).1 (inverse e (p.1-c,p.2)).2).1+c,
      (bends e (inverse e (p.1-c,p.2)).1 (inverse e (p.1-c,p.2)).2).2) = p
    rw [hv]
    simp only [sub_add_cancel,Prod.mk.eta]
  simp only [f,h₁,ENNReal.coe_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end

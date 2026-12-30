module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Cover
import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Tactic.Linarith

/-! The exterior estimate uses a central time in a two-circle motion.
For the interior estimate only one supporting circle moves, with the
junction held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real MeasureTheory
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {w l d : ℝ}

theorem Duration.sweep {f : ℝ × ℝ → ℝ≥0∞}
    {P : ℝ × ℝ → ℝ → VonNeumannAlgebra H} {Y : ℝ × ℝ → VonNeumannAlgebra H}
    (hl : Duration l) (v : Vacuum ξ) (hw : w ∈ small) (hd : d ∈ Ioc 0 (l/2))
    (h : ∀ p ∈ launch, MonotoneOn (P p) (Icc 0 l) ∧ Apart (P p l) (Y p) ∧
      Approximable (Y p) ∧ ∀ t ∈ Icc 0 (l-d),
      f (pair w (t+d/2) p) ≤ chargeAt ξ (P p t) (P p (t+d)) (Y p)) :
    (∫⁻ p in core, f p) ≤ ENNReal.ofReal (2*d/l) *
      ((2:ℝ≥0∞)^2 * ∫⁻ p in launch, chargeAt ξ (P p 0) (P p l) (Y p)) := by
  have ht (t : ℝ) (ht : t ∈ Icc 0 (l-d)) : t+d/2 ∈ Icc 0 l :=
    ⟨by linarith only [ht.1,hd.1],by linarith only [ht.2,hd.1]⟩
  refine Tip.pack_time (U := fun t => pair w (t+d/2)) v compact_launch.measurableSet
    hd.1 hd.2 (fun t h' => (hl.control _ hw _ (ht t h')).1.continuousOn) ?_ h
  intro t h'
  simpa only [ENNReal.coe_ofNat] using Tip.area_cover compact_launch.measurableSet
    (hl.control _ hw _ (ht t h')).1 (hl.cover hw (ht t h'))

variable {a b : ℝ} {P : ℝ → VonNeumannAlgebra H} {Y : VonNeumannAlgebra H}

theorem slide {f : ℝ → ℝ≥0∞}
    (v : Vacuum ξ) (hd : d ∈ Ioc 0 (l/2)) (hp : MonotoneOn P (Icc (a-l) (b+l)))
    (hy : Apart (P (b+l)) Y) (hm : Approximable Y)
    (h : ∀ r ∈ Icc a b, f r ≤ chargeAt ξ (P r) (P (r+d)) Y) :
    (∫⁻ r in Icc a b, f r) ≤ ENNReal.ofReal (2*d/l) *
      (volume (Icc (a-l) b) * chargeAt ξ (P (a-l)) (P (b+l)) Y) := by
  let S := Icc (a-l) b
  let U := fun (t r : ℝ) => r+t
  have hl : 0 < l := by linarith only [hd.1,hd.2]
  have hs : MeasurableSet S := measurableSet_Icc
  have he (t : ℝ) : LipschitzOnWith 1 (U t) S := by
    refine LipschitzOnWith.of_dist_le_mul fun r _ s _ => ?_
    simp only [U,Real.dist_eq,add_sub_add_right_eq_sub,NNReal.coe_one,one_mul,le_refl]
  have hc (t : ℝ) (ht : t ∈ Icc 0 (l-d)) : Icc a b ⊆ U t '' S := by
    intro z hz
    exact ⟨z-t,⟨by linarith only [ht.2,hz.1,hd.1],by linarith only [ht.1,hz.2]⟩,sub_add_cancel ..⟩
  have hi (r : ℝ) (hr : r ∈ S) (t : ℝ) (ht : t ∈ Icc 0 l) : r+t ∈ Icc (a-l) (b+l) :=
    ⟨hr.1.trans (le_add_of_nonneg_right ht.1),add_le_add hr.2 ht.2⟩
  have hu := Tip.pack_time (μ := volume) (T := Icc a b) (c := (1:ℝ≥0∞))
    (f := (Icc a b).indicator f) (A := fun r t => P (r+t)) (Y := fun _ => Y)
    (U := U) v hs hd.1 hd.2 (fun t _ => (he t).continuousOn)
    (fun t ht => by simpa only [ENNReal.coe_one] using Tip.length_cover hs (he t) (hc t ht))
  have hu' : (∫⁻ r in Icc a b, (Icc a b).indicator f r) = ∫⁻ r in Icc a b, f r :=
    setLIntegral_congr_fun measurableSet_Icc fun _ hr => indicator_of_mem hr _
  rw [← hu']
  refine le_trans (hu ?_) ?_
  · intro r hr
    refine ⟨fun s hs t ht hst => hp (hi r hr s hs) (hi r hr t ht) (add_le_add_right hst r),
      hy.mono (hp (hi r hr l (right_mem_Icc.mpr hl.le)) ⟨(hi r hr l
        (right_mem_Icc.mpr hl.le)).1.trans (add_le_add hr.2 le_rfl),le_rfl⟩
          (add_le_add hr.2 le_rfl)) le_rfl,hm,fun t _ => ?_⟩
    by_cases hz : r+t ∈ Icc a b
    · rw [show U t r = r+t from rfl,indicator_of_mem hz,← add_assoc]
      exact h _ hz
    rw [show U t r = r+t from rfl,indicator_of_notMem hz]
    exact bot_le
  rw [one_mul,mul_comm (volume _),← setLIntegral_const]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hs fun r hr => ?_) bot_le
  have h₁ := hi r hr 0 (left_mem_Icc.mpr hl.le)
  have h₂ := hi r hr l (right_mem_Icc.mpr hl.le)
  have h₃ := h₁.1.trans h₁.2
  exact chargeAt_le_of_interval v.unit (hp ⟨le_rfl,h₃⟩ h₁ h₁.1)
    (hp h₂ ⟨h₃,le_rfl⟩ h₂.2) (hy.mono (hp h₁ ⟨h₃,le_rfl⟩ h₁.2) le_rfl) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end

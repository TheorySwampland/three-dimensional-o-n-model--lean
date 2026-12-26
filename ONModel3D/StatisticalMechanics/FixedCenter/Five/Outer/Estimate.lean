module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Field

/-! Averages of the displacement and the rotated fourth harmonic on the exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


open Five.Path (gap radial massSum sum_cont)

theorem radial_local {d : V → ℝ} (hd : Box d) (a b : ℝ) :
    b * avg d (P.field a d) (radial d) ≤ P.gain (P.test radial b) d + P.gain (P.test gap a) d := by
  have hf : Weight d (P.field a d) := force_weight _ _ _ _ _
  have hc : Continuous fun w : V → ℝ => a * massSum w := continuous_const.mul sum_cont
  have hr : Continuous fun w => b * radial d w := continuous_const.mul (Path.radial_cont d)
  have h₁ := P.local_test (f := P.field a) (g := P.test radial b) hd hf (P.test_weight radial_cont _ _)
    (U := fun w => b * radial d w - a * massSum w) (hr.sub hc) (by
      intro w _
      change (P.common d w * Real.exp (a * massSum w)) * _ ≤ P.common d w * Real.exp (b * radial d w)
      rw [mul_assoc,← Real.exp_add,add_sub_cancel])
  rw [hf.sub (U := fun w => b * radial d w) (W := fun w => a * massSum w) hd
    hr.continuousOn hc.continuousOn,avg_mul,avg_mul] at h₁
  linarith only [h₁,P.field_high hd a]

def displacement (d : V → ℝ) := avg d (P.positive d) (gap d)
def harmonic (a : ℝ) (d : V → ℝ) := avg d (P.field a d) (radial d)

theorem int_displacement : Integrable (fun η => P.displacement (P.total η)) P.γ :=
  P.int_avg P.positive_cont P.positive_pos gap_cont

theorem int_harmonic (a : ℝ) : Integrable (fun η => P.harmonic a (P.total η)) P.γ :=
  P.int_avg (P.field_cont a) (P.field_pos a) radial_cont

theorem int_gain (hg : Continuous (Function.uncurry g)) (a : ℝ) :
    Integrable (fun η => P.gain (P.test g a) (P.total η)) P.γ :=
  P.int_of_cont (P.gain_cont (P.test_cont hg a) (P.test_pos _ _))

variable [DecidableEq V] {D t : ℝ}

theorem displacement_le (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) (a : ℝ) :
    a * (∫ η, P.displacement (P.total η) ∂P.γ) ≤
      P.pressure (P.test gap a) + 2 * (D*t^2*Fintype.card V) := by
  let B := D*t^2*Fintype.card V
  have hi := P.int_gain gap_cont a
  have h := integral_mono_ae (P.int_displacement.const_mul a) (hi.add (integrable_const B))
    (P.ae_box.mono fun _ hd => P.first_local hn ht hs hd a)
  rw [integral_const_mul,integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
  unfold B at h
  linarith only [h,P.compare hn ht hs (P.test_cont gap_cont a) (P.test_pos _ _)]

theorem harmonic_le (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) (a b : ℝ) :
    b * (∫ η, P.harmonic a (P.total η) ∂P.γ) ≤
      P.pressure (P.test radial b) + P.pressure (P.test gap a) + 2 * (D*t^2*Fintype.card V) := by
  have hi := P.int_gain radial_cont b
  have hj := P.int_gain gap_cont a
  have h := integral_mono_ae ((P.int_harmonic a).const_mul b) (hi.add hj)
    (P.ae_box.mono fun _ hd => P.radial_local hd a b)
  rw [integral_const_mul,integral_add' hi hj] at h
  linarith only [h,P.compare hn ht hs (P.test_cont radial_cont b) (P.test_pos _ _),
    P.compare hn ht hs (P.test_cont gap_cont a) (P.test_pos _ _)]

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end

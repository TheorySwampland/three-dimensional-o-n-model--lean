module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Local

/-! Center the quadratic field by the symmetry of the unperturbed split. -/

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
variable {d : V → ℝ}

theorem sum_flip (d w : V → ℝ) : massSum (d-w) = massSum d - massSum w := by
  simp only [massSum,Pi.sub_apply,sum_sub_distrib]

abbrev field (a : ℝ) (d : V → ℝ) := force P.u P.v P.J d a

theorem field_cont (a : ℝ) : Continuous (Function.uncurry (P.field a)) :=
  P.common_cont.mul (continuous_const.mul (sum_cont.comp continuous_snd)).rexp

theorem field_pos (a : ℝ) (d w : V → ℝ) : 0 < P.field a d w :=
  mul_pos (P.common_pos _ _) (Real.exp_pos _)

theorem mean_sum (hd : Box d) :
    2 * avg d (P.common d) massSum = massSum d := by
  have hw : Weight d (P.common d) := base_weight P.u P.v P.J d
  have he := hw.avg_flip hd sum_cont
  rw [show (fun w => P.common d (d-w)) = P.common d from funext (base_flip _ _ _ _),
    show (fun w => massSum (d-w)) = (fun w => massSum d - massSum w) from funext (sum_flip d),
    hw.sub (U := fun _ => massSum d) (W := massSum) hd continuousOn_const sum_cont.continuousOn,
    hw.const hd] at he
  linarith only [he]

theorem field_low (hd : Box d) (a : ℝ) :
    a * massSum d ≤ 2 * P.gain (P.field a) d := by
  have hw : Weight d (P.common d) := base_weight P.u P.v P.J d
  have h₁ := P.local_test (f := P.common) (g := P.field a) hd hw (force_weight _ _ _ _ _)
    (U := fun w => a * massSum w) (continuous_const.mul sum_cont) (fun _ _ => le_rfl)
  rw [avg_mul] at h₁
  linarith only [h₁,P.gain_nonneg (f := P.common) hw hd (fun _ => le_rfl),
    congrArg (a * ·) (P.mean_sum hd)]

theorem field_high (hd : Box d) (a : ℝ) :
    a * avg d (P.field a d) massSum ≤ P.gain (P.test gap a) d + P.gain (P.field a) d := by
  have hf : Weight d (P.field a d) := force_weight _ _ _ _ _
  have hc : Continuous fun w : V → ℝ => a * massSum w := continuous_const.mul sum_cont
  have h₁ := P.local_test (f := P.field a) (g := P.test gap a) hd hf (P.test_weight gap_cont _ _)
    (U := fun w => a * massSum w - a * massSum d) (hc.sub continuous_const) (by
      intro w _
      change (P.common d w * Real.exp (a * massSum w)) * _ ≤ P.common d w * Real.exp (a * gap d w)
      rw [mul_assoc,← Real.exp_add,Path.gap_eq,sum_flip,
        show a * massSum w + (a * massSum w - a * massSum d) =
          a * (massSum w - (massSum d - massSum w)) by ring])
  rw [hf.sub (U := fun w => a * massSum w) (W := fun _ => a * massSum d) hd
    hc.continuousOn continuousOn_const,avg_mul,hf.const hd] at h₁
  linarith only [h₁,P.field_low hd a]

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end

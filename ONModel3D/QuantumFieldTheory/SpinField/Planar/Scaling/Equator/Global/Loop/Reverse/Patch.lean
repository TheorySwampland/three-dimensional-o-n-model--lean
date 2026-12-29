module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Partition
public import UniqueCFT.Entropy.TubeArea

/-! # A quadratic bound for a mixed increment of the polygon entropy

Sending a horizontal segment along an oblique segment leaves a single
unmatched patch. Every point of the inner half disk at each new root
has strictly smaller normal coordinate and is already conditioned on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

namespace Slant

variable {S : Finset Sweep.Site → ℝ} {M K h r : ℝ} {A B : Set ℂ} {a : Circle} {x z : ℂ}
variable (p : Slant A B a x h r)

include p

theorem middle_fee (hs : StripEntropy S M) (hw : Sweep.Window B) (ho : IsOpen B)
    (hz : z ∈ front B h) (hl : x.im + (h • (a:ℂ)).im ≤ z.im) (hu : z.im ≤ x.im) :
    fee S B a h z ≤ TwoSided.pressure S (Step.halfDisk r) 0 := by
  refine Shoulder.Corner.half_le hs.submod hs.site (past_window hw ho a h z).measurable a ?_
  intro w hw'
  apply early
  · obtain ⟨s,hs',u,hu',hzu⟩ := p.middle hz hl hu
    refine ⟨u,hu',?_⟩
    rw [hzu,← add_assoc,add_sub_cancel_right,← add_assoc]
    exact p.move hs' (p.inset w hw')
  apply Anchor.key_lt.mpr
  left
  rw [normal_add,normal,LinearIsometryEquiv.symm_apply_apply]
  linarith only [(show w.im < 0 from hw'.2)]

theorem mixed (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hw : Sweep.Window A) (ho : IsOpen A) (hw' : Sweep.Window B) (ho' : IsOpen B)
    (hK : 0 ≤ K) (hp : r^2 * TwoSided.pressure S (Step.halfDisk r) 0 ≤ K) :
    elongated S B h - elongated S B 0 ≤
      elongated S A h - elongated S A 0 + π*(3*h)^2 * (K/r^2) := by
  have hA := front_window hw ho h
  have hB := front_window hw' ho' h
  have hi := fee_integrable hs hw ho a h
  have hj := fee_integrable hs hw' ho' a h
  have ht (z : ℂ) : fee S B a h z ≤ fee S A a h z := by
    simpa only [add_zero] using fee_le hs hw ho hw' ho' a h (d := 0)
      (fun _ hu => by simpa using p.subset hu) z
  have hb (z : ℂ) : fee S B a h (z + h • (a:ℂ)) ≤ fee S A a h z :=
    fee_le hs hw ho hw' ho' a h (fun _ hu => p.move ⟨p.width.le,le_rfl⟩ hu) z
  rw [← fee_integral hs he hw' ho' a p.width.le,← fee_integral hs he hw ho a p.width.le]
  refine (p.matched hA.measurable hB.measurable hi hj ht hb).trans (add_le_add le_rfl ?_)
  let T := high (low (front B h) x.im) (x.im + (h • (a:ℂ)).im)
  have hm : MeasurableSet T := high_measurable (low_measurable hB.measurable _) _
  have hu : T ⊆ ball x (3*h) :=
    fun _ hz => p.middle_ball hz.1.1 hz.2 hz.1.2.le
  have hf : IntegrableOn (fun _ => K/r^2) T :=
    integrableOn_const (isBounded_ball.subset hu).measure_lt_top.ne
  have hh : (∫ z in T, fee S B a h z) ≤ ∫ _z in T, K/r^2 := by
    refine setIntegral_mono_on (hj.mono_set (fun _ hz => hz.1.1)) hf hm (fun z hz => ?_)
    exact (p.middle_fee hs hw' ho' hz.1.1 hz.2 hz.1.2.le).trans
      ((le_div_iff₀' (sq_pos_of_pos p.radius)).mpr hp)
  refine hh.trans ?_
  rw [setIntegral_const,smul_eq_mul,← area_ball x (mul_nonneg (by norm_num) p.width.le)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono hu isBounded_ball.measure_lt_top.ne)
    (div_nonneg hK (sq_nonneg _))

end Slant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end

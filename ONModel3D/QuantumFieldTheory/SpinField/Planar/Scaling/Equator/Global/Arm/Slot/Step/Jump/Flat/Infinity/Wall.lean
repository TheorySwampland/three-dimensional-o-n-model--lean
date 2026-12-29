module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.Tactic.Linarith

/-! # A tilted comparison for the far end of the strip

Center the chart at a point of the left margin. A slightly tilted
half-plane covers the displacement at large distances. On the other side
of the root the missing triangle lies in a shrinking bounded patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

variable {S : Finset Sweep.Site → ℝ} {b R e p d L K : ℝ}



def chart (e L p : ℝ) :=
  {z : ℂ | z.re + p ∈ Ioo 0 (4*L) ∧ z.im < step e L (z.re+p)}

def sector (p d : ℝ) :=
  {z : ℂ | z.im < z.re * tan d ∧ 0 < z.re + p}

theorem measurable_chart (e L p : ℝ) : MeasurableSet (chart e L p) :=
  (measurableSet_Ioo.preimage (Complex.measurable_re.add_const _)).inter
    (measurableSet_lt Complex.measurable_im
      ((measurable_step _ _).comp (Complex.measurable_re.add_const _)))

theorem measurable_sector (p d : ℝ) : MeasurableSet (sector p d) :=
  (measurableSet_lt Complex.measurable_im (Complex.measurable_re.mul_const _)).inter
    (measurableSet_lt measurable_const (Complex.measurable_re.add_const _))

theorem chart_read (hf : Inner.FlipInvariant S) (e L p : ℝ) :
    read S e L p = inside S (chart e L p) 0 := by
  let a : Circle := ⟨-Complex.I,by
    change -Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_neg,Complex.norm_I]⟩
  let v := Complex.mk 0 (-p)
  let A := (fun z : ℂ => z + v) ⁻¹' Shoulder.Corner.front (4*L) (step e L)
  have he (z : ℂ) : (a:ℂ) * conj z ∈ A ↔ z ∈ chart e L p := by
    simp only [A,mem_preimage,Shoulder.Corner.front,chart,mem_ofPred_eq,v,
      show (a:ℂ) = -Complex.I from rfl,neg_mul,Complex.add_im,Complex.add_re,
      Complex.neg_im,Complex.neg_re,Complex.I_mul_im,Complex.I_mul_re,
      Complex.conj_re,Complex.conj_im,neg_neg,add_zero,← neg_add,neg_lt_neg_iff]
  have h₁ := inside_translate (A := A) (B := Shoulder.Corner.front (4*L) (step e L))
    S v (fun _ => Iff.rfl) 0
  have h₂ := Inner.Polygon.rootCost_reflect hf a he 0
  rw [zero_add] at h₁
  rw [map_zero,mul_zero] at h₂
  exact h₁.trans h₂

theorem read_abs (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hp : p ∈ Ioo 0 (L/2)) (e : ℝ) :
    |read S e L p| ≤ Erase.B S p := by
  rw [chart_read hf]
  have hx (w : ℂ) (hw : w ∈ Step.halfDisk p) : -p < w.re ∧ w.re < p := by
    have h : ‖w‖ < p := by simpa only [Metric.mem_ball,dist_zero_right] using hw.1
    exact abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt h)
  refine lower_half_abs hs.submod hs.site he (measurable_chart ..) 1 ?_ ?_
  · intro w hw
    have hw' := hx w hw
    simp only [rotation_apply,Circle.coe_one,one_mul,add_zero,chart,mem_ofPred_eq,step,
      ite_eq_left (by linarith only [hw'.2,hp.2] : w.re+p < L)]
    exact ⟨⟨by linarith only [hw'.1],by linarith only [hw'.2,hp.1,hp.2]⟩,hw.2⟩
  intro w hw
  have hw' := hx w hw
  simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul,add_zero,chart,
    mem_ofPred_eq,Complex.neg_re,Complex.neg_im,step,
    ite_eq_left (by linarith only [hw'.1,hp.2] : -w.re+p < L)]
  exact fun h => (neg_pos.mpr (show w.im < 0 from hw.2)).not_ge h.2.le

theorem chart_subset (hp : p ∈ Ioo 0 (L/2)) (hd : 0 < tan d)
    (hl : e / tan d ≤ L/2) : chart e L p ⊆ sector p d ∪ Scale.Cap.patch p d := by
  rintro z ⟨⟨hx,_⟩,hy⟩
  rw [step] at hy
  split at hy
  · by_cases ht : z.im < z.re * tan d
    · exact Or.inl ⟨ht,hx⟩
    have hr : z.re < 0 := by
      by_contra! hn
      exact ht (hy.trans_le (mul_nonneg hn hd.le))
    have ha : -2*p ≤ z.re := by linarith only [hp.1,hx]
    exact Or.inr ⟨ha,hr,(mul_le_mul_of_nonneg_right ha hd.le).trans (not_lt.mp ht),hy⟩
  rename_i hh
  have ha : e / tan d ≤ z.re := hl.trans (by linarith only [hh,hp.2])
  exact Or.inl ⟨hy.trans_le ((div_le_iff₀ hd).mp ha),hx⟩

theorem lower (hs : StripEntropy S b) (hf : Inner.FlipInvariant S)
    (hp : p ∈ Ioo 0 (L/2)) (hd : 0 < tan d) (hl : e / tan d ≤ L/2) :
    inside S (sector p d ∪ Scale.Cap.patch p d) 0 ≤ read S e L p := by
  rw [chart_read hf]
  exact inside_antitone hs.submod hs.site (measurable_chart ..)
    ((measurable_sector ..).union (Scale.Cap.measurable_patch ..)) (chart_subset hp hd hl) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end

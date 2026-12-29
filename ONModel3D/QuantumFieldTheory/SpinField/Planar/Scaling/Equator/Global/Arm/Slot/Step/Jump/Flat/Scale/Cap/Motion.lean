module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In coordinates centered at the root and facing back from the cut,
the terminal line is fixed. Rotating the other line about the root
gives a sharp corner at fixed perpendicular distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b N t r p d : ℝ}

def view (b N t r p : ℝ) : Set ℂ :=
  {z | -r * cos (t-b) < (N-p-z.re) * cos b - z.im * sin b ∧
       z.im < max 0 ((z.re-(N-p))*tan t) ∧ z.im < (z.re+p)*tan b}

def wedge (b p d : ℝ) : Set ℂ :=
  {z | z.im < z.re * tan d ∧ z.im < (z.re+p) * tan b}

theorem measurable_view (b N t r p : ℝ) : MeasurableSet (view b N t r p) := by
  have hx := Complex.measurable_re
  have hy := Complex.measurable_im
  exact (measurableSet_lt measurable_const (((measurable_const.sub hx).mul_const _).sub
    (hy.mul_const _))).inter ((measurableSet_lt hy
      (measurable_const.max ((hx.sub_const _).mul_const _))).inter
        (measurableSet_lt hy ((hx.add_const _).mul_const _)))

theorem measurable_wedge (b p d : ℝ) : MeasurableSet (wedge b p d) :=
  (measurableSet_lt Complex.measurable_im (Complex.measurable_re.mul_const _)).inter
    (measurableSet_lt Complex.measurable_im ((Complex.measurable_re.add_const _).mul_const _))

theorem view_read (hf : Inner.FlipInvariant S) (b N t r p : ℝ) :
    inside S (Pose.chart b N t r) ((N-p : ℝ) : ℂ) = inside S (view b N t r p) 0 := by
  let A := (fun w : ℂ => w + ((N-p : ℝ) : ℂ)) ⁻¹' Pose.chart b N t r
  have he (w : ℂ) : ((-1 : Circle) : ℂ) * conj w ∈ A ↔ w ∈ view b N t r p := by
    simp only [A,mem_preimage,Pose.chart,view,mem_ofPred_eq,Circle.coe_neg,Circle.coe_one,
      neg_one_mul,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,neg_neg,add_zero]
    rw [show -w.re + (N-p) = N-p-w.re by ring,neg_sub,
      show N - (N-p-w.re) = w.re+p by ring]
  have h₁ := inside_translate (A := A) (B := Pose.chart b N t r) S ((N-p : ℝ) : ℂ)
    (fun _ => Iff.rfl) 0
  have h₂ := Inner.Polygon.rootCost_reflect hf (-1) he 0
  rw [zero_add] at h₁
  rw [map_zero,mul_zero] at h₂
  exact h₁.trans h₂

private theorem wedge_iff (hb : b ∈ Ioo 0 (π/2)) (hd : d ∈ Ico 0 b) (p : ℝ) (w : ℂ) :
    rotation (Circle.exp (-d)) w + ((p * (sin b / sin (b-d)) : ℝ) : ℂ) ∈ sharp (b-d) ↔
      w ∈ wedge b p d := by
  have hc := cos_pos_of_mem_Ioo (show d ∈ Ioo (-(π/2)) (π/2) from
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le hd.1,hd.2.trans hb.2⟩)
  have hc' := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from
    ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hb.1,hb.2⟩)
  have hs := acute_sine (show b-d ∈ Ioo 0 (π/2) from
    ⟨sub_pos.mpr hd.2,(sub_le_self _ hd.1).trans_lt hb.2⟩)
  have he : sin (b-d) * (p * (sin b / sin (b-d))) = p * sin b := by
    rw [mul_left_comm,mul_div_cancel₀ _ hs.ne']
  have hu : sin (b-d) * (Pose.level d w).re - cos (b-d) * (Pose.level d w).im =
      sin b * w.re - cos b * w.im := by
    rw [Pose.level_re,Pose.level_im]
    conv_rhs =>
      rw [← sub_add_cancel b d,sin_add,cos_add]
    ring
  rw [← Pose.level]
  simp only [sharp,wedge,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
    Complex.add_re,Complex.ofReal_re,mul_add,he,gt_iff_lt]
  constructor
  · rintro ⟨hx,hy⟩
    rw [Pose.level_im] at hx
    exact ⟨by rw [tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc]; exact sub_neg.mp hx,
      by rw [tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc']; linarith only [hy,hu]⟩
  rintro ⟨hx,hy⟩
  rw [tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc] at hx
  rw [tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc'] at hy
  exact ⟨by rw [Pose.level_im]; exact sub_neg.mpr hx,by linarith only [hy,hu]⟩

theorem wedge_read (S : Finset Sweep.Site → ℝ) (hb : b ∈ Ioo 0 (π/2))
    (hd : d ∈ Ico 0 b) (p : ℝ) :
    inside S (wedge b p d) 0 = projected S b (b-d) p := by
  have h := inside_motion S _ _ (wedge_iff hb hd p) 0
  rw [map_zero,zero_add] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end

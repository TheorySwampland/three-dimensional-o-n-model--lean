module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Compression

/-! # A joint open domain for the inverse compression and the logarithm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

def adjusted (ε : ℝ) (z : ℂ) : ℂ := shift (-ε) (chart z)

def Safe (ε : ℝ) (z : ℂ) : Prop :=
  z ∈ slit ∧ 1 + ((-ε : ℝ) : ℂ)*chart z ≠ 0 ∧
    |(adjusted ε z).im| < (adjusted ε z).re

theorem safe_zero (hz : z ∈ slit) (hc : Real.cosh z.im + Real.cos z.re < 2) : Safe 0 z := by
  refine ⟨hz, by simp, ?_⟩
  simpa only [adjusted,neg_zero,shift_zero] using chart_sector hz hc

theorem Safe.re (h : Safe ε z) : 0 < (adjusted ε z).re :=
  (abs_nonneg _).trans_lt h.2.2

theorem Safe.log (h : Safe ε z) :
    |(Complex.log (adjusted ε z)).im| < Real.pi/4 := by
  rw [log_im]
  exact sector_arg h.2.2

theorem Safe.diff (h : Safe ε z) :
    DifferentiableAt ℂ (fun w => Complex.log (adjusted ε w)) z :=
  (differentiableAt_log (mem_slitPlane_iff.mpr (.inl h.re))).comp z
    ((shift_diff h.2.1).comp z (chart_diff h.1))

theorem safe_open : IsOpen {p : ℝ × ℂ | Safe p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨ε,z⟩ (h : Safe ε z)
  have he : ContinuousAt (fun p : ℝ × ℂ => -p.1) (ε,z) := continuous_fst.neg.continuousAt
  have hz : ContinuousAt (fun p : ℝ × ℂ => chart p.2) (ε,z) :=
    (chart_diff h.1).continuousAt.comp' (f := Prod.snd) (x := (ε,z)) continuous_snd.continuousAt
  have hd : ContinuousAt (fun p : ℝ × ℂ => 1 + ((-p.1:ℝ):ℂ)*chart p.2) (ε,z) :=
    continuousAt_const.add ((continuous_ofReal.continuousAt.comp he).mul hz)
  have hu : ContinuousAt (fun p : ℝ × ℂ => adjusted p.1 p.2) (ε,z) :=
    (shift_continuousAt h.2.1).comp' (f := fun p : ℝ × ℂ => (-p.1,chart p.2))
      (x := (ε,z)) (he.prodMk hz)
  have hi := (continuous_im.continuousAt.comp hu).abs
  have hr := continuous_re.continuousAt.comp hu
  exact ((continuous_snd.continuousAt.eventually (slit_open.mem_nhds h.1)).and
    ((hd.eventually_ne h.2.1).and (hi.eventually_lt hr h.2.2)))

theorem adjusted_real (ε x : ℝ) : ((adjusted ε x).re : ℂ) = adjusted ε x := by
  have hh := shift_real (-ε) (chart x).re
  rw [chart_real] at hh
  exact hh

theorem Safe.log_real {x : ℝ} (h : Safe ε x) :
    Complex.log (adjusted ε x) = (Real.log (adjusted ε x).re : ℂ) := by
  rw [Complex.ofReal_log h.re.le, adjusted_real]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end

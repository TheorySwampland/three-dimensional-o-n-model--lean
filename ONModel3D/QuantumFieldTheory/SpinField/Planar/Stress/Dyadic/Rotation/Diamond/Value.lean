module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Safe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Cross

/-! # Pulling the logarithmic diamond back to the two diagonal momenta -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

open Critical.Rotation (diamondValue)
open NonzeroQFT.SpectralWedge (logDiamond isOpen_logDiamond)

variable {f : ℝ → ℝ → ℂ}

/-- One common value at a pair of diagonal momenta. -/
def value (ε : ℝ) (f : ℝ → ℝ → ℂ) (u : ℂ × ℂ) :=
  diamondValue (trace ε f) (Complex.log (adjusted ε u.1), Complex.log (adjusted ε u.2))

theorem value_diff (hf : Slice f) (hg : Slice (Function.swap f)) (he : 0 < ε) (he' : ε < 1)
    (hz : Safe ε z) (hw : Safe ε w) : DifferentiableAt ℂ (value ε f) (z,w) := by
  have hmem : (Complex.log (adjusted ε z), Complex.log (adjusted ε w)) ∈
      logDiamond (Real.pi/2) := by
    change |(Complex.log (adjusted ε z)).im| + |(Complex.log (adjusted ε w)).im| < Real.pi/2
    linarith only [hz.log,hw.log]
  have ht := (compressed_cross hf hg he he').diamond_diff.differentiableAt
    ((isOpen_logDiamond _).mem_nhds hmem)
  exact ht.comp (z,w) ((hz.diff.comp (f := Prod.fst) (z,w) differentiableAt_fst).prodMk
    (hw.diff.comp (f := Prod.snd) (z,w) differentiableAt_snd))

theorem recover (he : 0 < ε) {x : ℝ} (hx : Safe ε x) :
    read ε (Real.exp (Real.log (adjusted ε x).re)) = x := by
  have hh : shift ε (adjusted ε x) = chart x := shift_inverse he hx.2.1 hx.re.le
  rw [read,Real.exp_log hx.re,abs_of_pos hx.re,adjusted_real,branch,hh,angle_chart hx.1,
    ofReal_re]

theorem value_real (hf : Slice f) (hg : Slice (Function.swap f)) (he : 0 < ε) (he' : ε < 1)
    {x y : ℝ} (hx : Safe ε x) (hy : Safe ε y) : value ε f (x,y) = f x y := by
  have hc := compressed_cross hf hg he he'
  change diamondValue (trace ε f)
    (Complex.log (adjusted ε x), Complex.log (adjusted ε y)) = _
  rw [hx.log_real,hy.log_real,hc.diamond_real,trace,recover he hx,recover he hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end

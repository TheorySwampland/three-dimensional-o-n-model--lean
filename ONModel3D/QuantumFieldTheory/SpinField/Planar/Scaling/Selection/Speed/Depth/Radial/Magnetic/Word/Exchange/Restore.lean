module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Recover

/-! Use the coarser of two sets of restoration constants at the two endpoints of the same finite comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Profile (Panel)
open scoped Classical

variable {A : Type} {B C c : ℝ}

theorem restore {T : Panel A} {u : T.Test → ℝ} {z : ℝ} {j : ℕ} {B' C' c' : ℝ}
    (h : T.Restores u z j B C c) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hb : B ≤ B') (hc : C ≤ C') (hr : c' ≤ c) :
    T.Restores u z j B' C' c' := by
  have hh : 0 ≤ B := zero_le_one.trans hB
  have hh' := hh.trans hb
  have hc' := hC.trans hc
  constructor
  · intro v hv
    exact (h.subword v hv).trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) _)
  refine h.total.trans ?_
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end

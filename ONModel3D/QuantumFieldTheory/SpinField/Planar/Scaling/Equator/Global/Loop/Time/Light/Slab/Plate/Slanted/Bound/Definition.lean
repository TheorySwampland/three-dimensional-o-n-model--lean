module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Base

/-! # The two open strips in an unfolded slanted slab -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Slanted

variable {n : ℕ}

/-- Read an ordinary transfer cut near the center of the short segment. -/
def forward (E : Slanted n) (T : ℕ+) (h R k : ℕ) {b : ℕ+}
    (x : Fin (6*R+1) → Flat.Layer n (wide T) b) : ℂ :=
  let q := (E.forwardPose T h R k).reduce (wide T) b
  let u := x (Angular.cellIndex (6*R) (E.forwardCut R)) ∘ q
  let v := x (Angular.cellIndex (6*R) (E.forwardCut R+1)) ∘ q
  if E.rev then E.probe.read v u else E.probe.read u v

/-- Read a conjugated transverse cut in the reflected long segment. -/
def backward (E : Slanted n) (T : ℕ+) (h R k : ℕ) {b : ℕ+}
    (x : Fin (h-8*R+1) → Flat.Layer n (wide T) b) : ℂ :=
  Transverse.value
    ⟨E.probe.conjugate, E.backwardPose h R, E.backwardCut T h R k, !E.rev⟩ (h-8*R) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Slanted
end

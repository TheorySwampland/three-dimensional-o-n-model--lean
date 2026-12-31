module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window

/-! Integer offsets measured from the middle of a moving time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Meet.Green

def index (R : ℕ → ℕ) (j : ℤ) (s : ℕ) := ((R s : ℤ)+j).toNat

theorem index_zero (R : ℕ → ℕ) (s : ℕ) : index R 0 s = R s := by simp [index]

variable {R : ℕ → ℕ} {l : Filter ℕ}

structure Inside (R : ℕ → ℕ) (j : ℤ) (s : ℕ) : Prop where
  eq : (index R j s : ℤ) - R s = j
  next : index R (j+1) s = index R j s + 1
  room : index R j s < 2*R s
  half : R s ≤ 2 * index R j s

theorem inside (hr : Tendsto R l atTop) (j : ℤ) : ∀ᶠ s in l, Inside R j s := by
  filter_upwards [hr.eventually (eventually_ge_atTop (2*j.natAbs+1))] with s hs
  constructor <;> unfold index <;> omega

theorem Inside.growth {s : ℕ} {j : ℤ} (h : Inside R j s) (γ : ℝ) :
    discount γ ((index R j s : ℤ) - R s) = Axis.growth γ j := by
  rw [h.eq,discount,Axis.growth,Nat.cast_natAbs,Int.cast_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end

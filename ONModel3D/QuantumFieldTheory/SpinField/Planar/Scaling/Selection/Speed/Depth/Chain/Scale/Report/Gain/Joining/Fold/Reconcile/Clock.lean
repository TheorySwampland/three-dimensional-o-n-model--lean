module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reading

/-! A bridge and each constituent of its Gram matrix start at the same inner sphere. Normalizing each individual word to one period changes their sampling times by different signed amounts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile

open Network
open Network.Flow (Frame)

variable {κ : Type} (F : Frame κ) (i j : Fin F.ends.count)

/-- The period removed by the table before it reads one specified word. -/
def clock (n : ℕ) : ℤ := Flow.period F.ratio.val F.period (F.bridge i j n)

/-- A negative lag reads a future visit. -/
def bridgeLag (l : ℕ) : ℤ := (((l+1)*F.long : ℕ) : ℤ) - clock F i j (l+1)

/-- The same lower endpoint as the bridge, with the two Gram templates at that endpoint. -/
def gramLag (l : ℕ) : ℤ := (((l+1)*F.long : ℕ) : ℤ) - clock F i j 0

theorem rescale (l : ℕ) (p : ℤ) :
    F.period^(-((((l+1)*F.long : ℕ) : ℤ)-p)) * F.period^(-p) =
      (F.ratio.val^(l+1))⁻¹ := by
  rw [← zpow_add₀ F.period_pos.ne',
    show -((((l+1)*F.long : ℕ) : ℤ)-p) + -p = -(((l+1)*F.long : ℕ) : ℤ) by omega,
    zpow_neg,zpow_natCast,Nat.mul_comm,pow_mul]
  rfl

theorem bridge_scale (l : ℕ) :
    F.period^(-bridgeLag F i j l) * F.period^(-clock F i j (l+1)) =
      (F.ratio.val^(l+1))⁻¹ :=
  rescale F l _

theorem gram_scale (l : ℕ) :
    F.period^(-gramLag F i j l) * F.period^(-clock F i j 0) =
      (F.ratio.val^(l+1))⁻¹ :=
  rescale F l _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile
end

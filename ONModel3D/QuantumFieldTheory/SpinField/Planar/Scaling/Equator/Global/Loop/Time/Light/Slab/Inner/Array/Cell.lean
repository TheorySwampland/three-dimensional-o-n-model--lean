module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical

/-! # The unfiltered eight time readings of an inner Gram trace -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family

variable {n : ℕ} (F : Family n) (T d : ℕ+) (h : ℕ)

/-- Read an insertion in the forward half of the periodic path or in its
conjugated reflected half. -/
def leg (x : ZMod (2*(h+1)) → Flat.Layer n T (2*d)) (i : Chess.Slot) (j : ℤ) : ℂ :=
  if i.1 = 0 then F.insertion T d h (fun j => x j.val) i.2 j
  else star (F.insertion T d h (fun j => x (-1-j.val)) i.2 j)

/-- The reflected slots use the conjugate linear filter on both sides. -/
def filter (i : Chess.Slot) : (ℤ → ℂ) →ₗ[ℂ] ℂ :=
  if i.1 = 0 then F.weight i.2 else dual (F.weight i.2)

theorem filter_cancellation {m H : ℕ} (hc : ∀ i, Cancellation m H (F.weight i))
    (i : Chess.Slot) : Cancellation m H (F.filter i) := by
  by_cases hi : i.1 = 0
  · simpa [filter, hi] using hc i.2
  · simpa [filter, hi] using (hc i.2).dual

/-- The pressure normalized, unfiltered periodic reading. -/
def cell (u : Chess.Slot → ℤ) : ℂ :=
  (Real.exp (-(T.val : ℝ)*(2*d.val)*(2*(h+1))*Flat.pressure) : ℂ) *
    Plate.total (Flat.layer n T (2*d)) (fun x => ∏ i : Chess.Slot, F.leg T d h x i (u i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Family
end

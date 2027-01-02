module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Pad

/-! Use a fixed extra count only on the final slice. The resulting
pressure and its volume refer to the same denominator at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ} (a : ∀ i, Slice (V i))
    (h : ∀ i, i < N → Edge (a i) (a (i+1)) R C L)
    (d : ℕ) (z : EndPoint ((a N).pad d) R C L)

namespace Padded

def extra (N d i : ℕ) := if i < N then 0 else d

def slices (a : ∀ i, Slice (V i)) (N d i : ℕ) := (a i).pad (extra N d i)

def edges (i : ℕ) (hi : i < N) :
    Edge (slices a N d i) (slices a N d (i+1)) R C L :=
  (h i hi).shift (extra N d (i+1)) (show extra N d i = 0 from ite_eq_left hi)

def finish : EndPoint (slices a N d N) R C L := by
  rw [slices,extra,ite_eq_right (lt_irrefl N)]
  exact z

def domain := chain (slices a N d) (edges a h d) (finish a d z)

def balanced : (domain a h d z).Balanced :=
  path (slices a N d) (edges a h d) (finish a d z)

local notation "T₀" => (Domain.Balanced.tower (balanced a h d z))

theorem transfer (i : ℕ) (hi : i < N) :
    (T₀).T i = mean (a i).flip (a (i+1)).flip (h i hi).step.transfer := by
  refine (at_transfer (slices a N d) (edges a h d) (finish a d z) i hi).trans ?_
  exact congrArg (mean (a i).flip (a (i+1)).flip)
    ((h i hi).shift_transfer (extra N d (i+1)) (show extra N d i = 0 from ite_eq_left hi))

theorem derivative (i : ℕ) (hi : i < N) :
    (T₀).D i =
      mean (a i).flip (push (a i).flip (a (i+1)).flip) (h i hi).step.derivative := by
  refine (at_derivative (slices a N d) (edges a h d) (finish a d z) i hi).trans ?_
  exact congrArg (mean (a i).flip (push (a i).flip (a (i+1)).flip))
    ((h i hi).shift_derivative (extra N d (i+1)) (show extra N d i = 0 from ite_eq_left hi))

theorem zero (i : ℕ) (hi : i < N) :
    (T₀).D i 0 = (h i hi).step.derivative 0 := by
  refine (at_zero (slices a N d) (edges a h d) (finish a d z) i hi).trans ?_
  exact congrFun ((h i hi).shift_derivative (extra N d (i+1))
    (show extra N d i = 0 from ite_eq_left hi)) 0

theorem pressure (i : ℕ) (hi : i < N) :
    (T₀).P i = (a i).layer.pressure (h i hi).step.scalar.a := by
  change (domain a h d z).P i = _
  rw [Domain.P,dite_eq_left hi]
  exact (h i hi).shift_pressure (extra N d (i+1)) (show extra N d i = 0 from ite_eq_left hi)

theorem count (i : ℕ) : (T₀).count i = (a i).layer.count + extra N d i := rfl

theorem measured (i : ℕ) (x : V i) (hx : x ∈ (a i).state) :
    (T₀).Z i x = (a i).layer.Z x :=
  (balanced a h d z).measured hx

theorem reflected (i : ℕ) (x : V i) :
    (a (i+1)).flip ((T₀).T i x) = (T₀).T i ((a i).flip x) :=
  (balanced a h d z).reflected i x

theorem reflected_derivative (i : ℕ) (x v : V i) :
    (a (i+1)).flip ((T₀).D i x v) = (T₀).D i ((a i).flip x) ((a i).flip v) :=
  (balanced a h d z).reflected_derivative i x v

end Padded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end

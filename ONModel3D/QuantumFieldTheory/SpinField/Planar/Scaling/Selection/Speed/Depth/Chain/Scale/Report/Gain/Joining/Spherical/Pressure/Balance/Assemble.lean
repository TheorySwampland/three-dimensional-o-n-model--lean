module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Edge

/-! Assemble the finite pressure domain with the verified change of
representative at every stage. Its zero-source differential can be read
back exactly from each original edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ} (a : ∀ i, Slice (V i))
    (h : ∀ i, i < N → Edge (a i) (a (i+1)) R C L) (z : EndPoint (a N) R C L)

def chain : Domain V N R C L where
  layer i := (a i).layer
  state i := (a i).state
  step i hi := (h i hi).step
  symmetric i hi := (h i hi).symmetric
  raw i hi := (h i hi).raw
  linear i hi := (h i hi).linear
  carry i hi := (h i hi).carry
  exchange i hi := (h i hi).exchange
  decode i hi := (h i hi).decode
  E := z.E
  f := z.f
  ι := z.ι
  B := z.B
  terminal := z.control

def path : (chain a h z).Balanced where
  flip i := (a i).flip
  twice i := (a i).twice
  commute i := (a i).commute
  linear i hi := by
    rw [Domain.D,dite_eq_left hi]
    exact (h i hi).derivative
  carry i hi := by
    rw [Domain.T,dite_eq_left hi]
    exact (h i hi).balanced
  agree i hi := by
    rw [Domain.T,dite_eq_left hi]
    exact (h i hi).agree

theorem at_transfer (i : ℕ) (hi : i < N) :
    (path a h z).tower.T i = mean (a i).flip (a (i+1)).flip (h i hi).step.transfer := by
  change mean (a i).flip (a (i+1)).flip ((chain a h z).T i) = _
  rw [Domain.T,dite_eq_left hi]
  rfl

theorem at_derivative (i : ℕ) (hi : i < N) :
    (path a h z).tower.D i =
      mean (a i).flip (push (a i).flip (a (i+1)).flip) (h i hi).step.derivative := by
  change mean (a i).flip (push (a i).flip (a (i+1)).flip) ((chain a h z).D i) = _
  rw [Domain.D,dite_eq_left hi]
  rfl

theorem at_zero (i : ℕ) (hi : i < N) :
    (path a h z).tower.D i 0 = (h i hi).step.derivative 0 := by
  refine ((path a h z).step i hi).trans ?_
  rw [Domain.D,dite_eq_left hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Balance.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Target

/-! The scalar and mixed responses are read on one
trajectory. In particular the contact and translated-leg
prices use exactly the widths of the same variation panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Set Stress.Fixed

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

theorem flux (s : Scene hν hS hp)
    (hf : Far.General s) (hh : Pole.General s) (hs : Seam.General s)
    (hp' : Seam.Pressure s) (hd : Seam.Delay s) : s.Uniform s.ExchangeLaw := by
  have hv := Variation.actual s s.ward
  have hg := Single.geometric s
  have hx := Single.target s hg (Single.geometric_outer s)
  have h₁ := Balance.linked hh hs hp' hd
  have h₂ := Rim.uniform hv
  have h₃ := Diagonal.general (Diagonal.uniform hx.general) (Diagonal.distant hf)
    (Contact.general hg)
  exact Balance.uniform h₁ h₂ h₃ (Rate.uniform hv hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

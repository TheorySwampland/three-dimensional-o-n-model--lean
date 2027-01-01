module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Device

/-! A depthwise datum consists of the neutral reading and the
localized response, before assembling all depths into a mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Atlas (Resolution Instrument Device Space)
open Letter.Packet.Field.Plane (mirrorTest)
variable {s : Resolution} {O : Instrument s I}

def shift (s : Resolution) (τ : ℝ) (N : ℕ) (i j : Fin (s.count N)) :=
  τ * (dist (s.center N i) (s.center N j) / s.radius N)

structure Sample (O : Instrument s I) (N : ℕ) where
  b : Fin (s.count N) → I → ℝ
  L : Fin (s.count N) → Fin (s.count N) → I → Field 2
  pair : ∀ i, b (s.pair N i) = b i
  bound : ∀ i j, |b i j| ≤ O.budget
  support : ∀ i j k f, s.cut N j f = 0 → L i j k f = 0
  reflect : ∀ i j k (f : Upper), L i j k f.val =
    L (s.pair N i) (s.pair N j) k (mirrorTest f.val)

namespace Sample

def zero (O : Instrument s I) (N : ℕ) : Sample O N where
  b := 0
  L := 0
  pair _ := rfl
  bound _ _ := by simpa using O.budget_pos.le
  support _ _ _ _ _ := rfl
  reflect _ _ _ _ := rfl

def Fits (x : Sample O N) (a : Schedule) (Q : FieldLaw 2)
    (p : Seminorm ℝ (SpinTest 2)) (d τ : ℝ) (M : SpinTest 2 → ℝ) :=
  Fitted a (O.grid N) Q p d M N (shift s τ N) x.b x.L

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end

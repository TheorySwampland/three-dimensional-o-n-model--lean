module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Advance

/-! Keep the finite observation, regional reference and predicted insertion on a single chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

structure Panel (Ω : Type) where
  I : Type
  [finite : Fintype I]
  region : Set Site
  kernel : Kernel Ω I
  charge : Scalar.Charge I

attribute [local instance] Panel.finite

namespace Panel

variable (P : Panel (↥V → A))

def Tracked (S : System (↥V → A) κ) (d : Fee κ) (n : ℕ)
    (X : (↥V → A) → Direction) (f : P.I → Direction) :=
  Prediction S.law d.k d.r P.region P.kernel X f (d.B^n) (d.η*n*d.B^n)

def score (d : Fee κ) (f : P.I → Direction) :=
  Scalar.costs P.charge d.k d.r d.u.β f

def cost (d : Fee κ) (f : P.I → Direction) :=
  (P.score d f).abs + d.u.L*(P.score d f).point

omit [Fintype A] in
theorem mass_le (d : Fee κ) (f : P.I → Direction) :
    P.charge.mass d.k d.r f ≤ P.cost d f :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans d.u.reserve.rate.multiple)
    (P.score d f).point_nonneg)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end

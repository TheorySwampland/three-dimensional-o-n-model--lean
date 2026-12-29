module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Exchange.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Density.Future

/-! The exchange relation on product bumps determines the relation for all local words and future real tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Vacuum QFTInfra.WightmanAxiom
open Projection.Inversion (region future)
open scoped ComplexConjugate

/-- Extend a verified single-leg ordered exchange from product bumps to arbitrary supported tests. -/
theorem exchange {W : JointDistribution 2 (Fin 2)} {δ : ℂ}
    (h : ∀ w : List Letter, (∀ b ∈ w, b.Local) → ∀ a : Letter,
      a.color = 0 → Projection.Inside future a.test →
      δ * moment W (w.map Letter.entry ++ [a.entry]) = conj δ * moment W (a.entry :: w.map Letter.entry)) :
    ∀ w : Word 2 (Fin 2), JointField.IsLocalWord region w →
      ∀ f : RealTest, Projection.Inside future f →
        δ * moment W (w ++ [(0,JointField.complexify f)]) =
          conj δ * moment W ((0,JointField.complexify f) :: w) :=
  exchange_of_slots (fun i _ hf hs L hL => Letter.dense i hf hs L hL)
    (fun _ hf hs L hL => Letter.dense_future 0 hf hs L hL) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end

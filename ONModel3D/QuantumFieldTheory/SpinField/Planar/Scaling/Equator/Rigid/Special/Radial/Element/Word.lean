module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex

/-! A smooth magnetic word on the bra side of a physical table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter NonGaussian Metric
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (space project)
open QFTInfra.Foundation (Config)
open Selection.Network.Mobius (Table)
open scoped InnerProductSpace

variable {m : ℕ}

/-- Place the table at time a and reflect the magnetic word through time zero. -/
def wordEntry (Q : FieldLaw 2) (l : Fin m → Fin 2) (f : Fin m → RealTest) (a : ℝ) (Z : Table) : ℝ :=
  ∫ x : Config 2 m, Real.sqrt (line Q 1) ^ m * (∏ i, f i (x i)) *
    Table.value (normalizedKernel Q)
      (Table.monic l (QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 ∘ x) * Table.place (a • QFTInfra.CFT.axis 0) Z)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

/-- Vacuum matrix elements on separated, compactly supported smooth tests. -/
def SmoothVacuum (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (J : space g.Q →ₗᵢ[ℂ] Hilbert hν (nested_le U hW) g.tends) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (f : Fin m → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) → (∀ i x, x ∈ tsupport ⇑(f i) → 0 < x 0) →
    FirstZero.Ball.Separate f → ∀ {u : Lp ℂ 2 g.Q.toMeasure},
    (⇑u =ᵐ[g.Q.toMeasure] fun ω => ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ)) →
    ∀ {ρ a b : ℝ} {Z : Table}, 0 < ρ → Z ∈ Table.Clean (ball 0 ρ) → 16*ρ < a → 16*ρ < b →
      ⟪J (project g.Q u), g.op hW g.cell Z a b (origin hν (nested_le U hW) g.tends)⟫_ℂ =
        (wordEntry g.Q l f a Z : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end

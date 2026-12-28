module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Coordinate

/-! Fix the measured column of a chart by the actual radial projection table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Set Module
open scoped Classical InnerProductSpace

variable {G U I κ : Type*} {T : ℝ → Type*} [Fintype κ]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]

open Uniqueness.Rank.Radial.Projection
open Residue (ReferenceData)

variable {W : Submodule ℝ G} [FiniteDimensional ℝ W]
    {b : OrthonormalBasis κ ℝ W} {u : I → G} {ε : ℝ}
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem radial (t : Table u W b ε) (Y : I → U →L[ℝ] ℝ) (A : W →L[ℝ] U)
    (h : ∀ i x, Y i (A x) = ⟪u i,x.val⟫_ℝ) :
    (projection t.row Y).comp A = t.readout.toContinuousLinearMap :=
  readout t.row Y A t.readout u h t.readout_apply

theorem reference (t : Table u W b ε) (Y : I → U →L[ℝ] ℝ)
    (Z : X → V) (f : X → X) (A : V → W →L[ℝ] U)
    (F : V → (κ → ℝ) →L[ℝ] U) (D : V → (κ → ℝ) →L[ℝ] κ → ℝ)
    (L : V →L[ℝ] U) (R : ∀ r, U →L[ℝ] T r)
    (hL : ‖L‖ ≤ 1) (hR : ∀ r ∈ Ioc (0:ℝ) 1, ‖R r‖ ≤ 1)
    (hY : ∀ r ∈ Ioc (0:ℝ) 1, ∀ j, ∃ B : T r →L[ℝ] ℝ, B.comp (R r) = Y j)
    (h : ∀ i x, Y i (A (Z 0) x) = ⟪u i,x.val⟫_ℝ) :
    ∃ S : ReferenceData X (κ → ℝ) V U T, S.Z = Z ∧ S.f = f ∧ S.W = F ∧ S.D = D ∧
      S.L = L ∧ S.R = R ∧ S.P = projection t.row Y ∧
      S.P.comp (A (S.Z 0)) = t.readout.toContinuousLinearMap :=
  ⟨⟨Z,f,F,D,L,projection t.row Y,R,hL,restricts t.row Y R hR hY⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,radial t Y _ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end

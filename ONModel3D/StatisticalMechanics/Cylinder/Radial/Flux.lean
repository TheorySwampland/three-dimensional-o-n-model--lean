module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Pairing
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Residual

/-! Use the same conditional gradient for the drift pairing and for the
block fourth moments of the extensive squared magnetization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory
open FixedCenter.Large.Projection (Poly visible outside)
open Conditional (F continuous_F blind_F)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h S : ℝ} {p : Site →+ T}

theorem flux {f : Fin N → (T → Spin N) → T → ℝ}
    (H : ∀ c, c ≠ 0 → ∃ C D, Cylinder.Blocks.Input β p h c (f c) C D S)
    (ψ : Poly T N) (hψ : ψ ∈ visible T 0 0) :
    (∫ σ, F β p h σ * Ghost.flux β p h ψ σ ∂Ghost.law N β p h) =
      ∑ c ∈ outside (0:Fin N) 0, ∫ σ, ∑ i, Sign.field β p h σ i * f c σ i *
        Ghost.w ψ c σ i ∂Ghost.law N β p h := by
  refine pairing (continuous_F N β p h) (blind_F N β p h) f ?_ ψ hψ
  intro c hc i
  obtain ⟨_,_,hI⟩ := H c hc
  exact ⟨hI.continuous_f i,hI.blind_f i,hI.changes_F i⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

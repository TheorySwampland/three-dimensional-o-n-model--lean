module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Displacement

/-! Every state fixed by the physical signed group through
energy three is primary. The proof uses all even magnetic words
and only the internal half-turn and spatial quarter turns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open Real

variable (s : Field.Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {ν : Collision.State} (h : Sample ν (normalizedKernel Q))

include s in
theorem primary_finite (p : ℝ) :
    FiniteDimensional ℝ (Primary (magneticExtension (normalizedKernel Q)) Δ p) := by
  have := s.finite p
  exact Submodule.finiteDimensional_of_le (primary_le_band _ _ _)

include h in
theorem primary (hΔ : 1/2 < Δ) (hp : p ≤ 3) :
    fixedEigen s ho p ≤ Primary (magneticExtension (normalizedKernel Q)) Δ p := by
  intro x hx
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hd : p - 1 ≤ 2 := by linarith only [hp]
  let G := magneticExtension (normalizedKernel Q)
  have he := mem_eigen.mp hx.1
  refine primary_mem.mpr ⟨he,?_⟩
  have hy (i : Fin 3) : ∃ y : Primary G Δ (p-1), Lowers i x y.val := by
    obtain ⟨y,_,hl⟩ := band_lowers hc hb he.band i
    exact ⟨⟨y,lower_primary s ho h hΔ hp hx hl⟩,hl⟩
  choose q hq using hy
  have hxy := quarter_lower s ho (by decide : (0:Fin 3) ≠ 1) hx.2 (hq 0) (hq 1)
  have hxz := quarter_lower s ho (by decide : (0:Fin 3) ≠ 2) hx.2 (hq 0) (hq 2)
  have hyz := quarter_lower s ho (by decide : (1:Fin 3) ≠ 2) hx.2 (hq 1) (hq 2)
  have := primary_finite s (p-1)
  have hL := Rotation.row (angular_positive hc hb _) hd (turns hc hb _)
    (q 0) (q 1) (q 2) (Subtype.ext hxy.1) (Subtype.ext hxy.2)
    (Subtype.ext hxz.1) (Subtype.ext hxz.2) (Subtype.ext hyz.1) (Subtype.ext hyz.2)
  obtain ⟨r,hr⟩ := exists_regular
  exact lower_sum_zero hc hb hr q hq (vanish hc hb hr hd _ hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end

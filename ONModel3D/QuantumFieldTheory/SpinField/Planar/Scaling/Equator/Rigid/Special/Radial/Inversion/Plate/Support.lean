module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Localized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An inverted localization gives a smooth operator in the
commutant after shrinking the disk. The motion is controlled
on a real neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular Region opposite)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {v w : H} {r b d e q : ℝ}
    {g : Germ R p (Fin 3)}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum
local notation "σ₀" => V.conjStarAlgEquiv


namespace Plate

variable (h : WallFilter.Plane.Region G (time R) V l)

include h

theorem twice (A : H →L[ℂ] H) : σ₀ (σ₀ A) = A := by
  change (V * V).conjStarAlgEquiv A = A
  rw [h.square]
  rfl

theorem vector (A : H →L[ℂ] H) : V (A Ω₀) = σ₀ A Ω₀ := by
  have he := moved_apply (U := fun _ => V) (X := A) 0 Ω₀
  change σ₀ A (V Ω₀) = V (A Ω₀) at he
  rw [h.fixed_flip] at he
  exact he.symm

theorem product (A B : H →L[ℂ] H) :
    V (A.adjoint (B Ω₀)) = (σ₀ A).adjoint (σ₀ B Ω₀) := by
  change V ((star A * B) Ω₀) = (star (σ₀ A) * σ₀ B) Ω₀
  rw [vector h,map_mul,map_star]

theorem complement {A : H →L[ℂ] H} {b r : ℝ} (hb : 0 < b)
    (ha : A ∈ smooth U₀ (G.net.alg (near r)))
    (hi : σ₀ A ∈ smooth U₀ (G.net.alg (near b))) :
    A ∈ smooth U₀ (G.net.alg (near (b⁻¹ / 2))).commutant := by
  have hm := (h.exterior hb).mp (h.group.mem_of_smooth hi)
  refine ⟨ha.1,?_⟩
  have ht : ∀ᶠ s : ℝ in 𝓝 0, b⁻¹/2 + |-s| ≤ b⁻¹ := by
    have hp : 0 < b⁻¹ := inv_pos.mpr hb
    have hl : Continuous (fun s : ℝ => b⁻¹/2 + |-s|) :=
      continuous_const.add continuous_neg.abs
    exact (hl.tendsto 0).eventually_le_const (by rw [neg_zero,abs_zero]; linarith)
  filter_upwards [ht] with s hs
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => ?_
  have hs' : moved U₀ Y (-s) ∈ G.net.alg (near b⁻¹) := by
    refine h.move hs ?_
    rw [moved,mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hY
  have he := congrArg (U₀ s).conjStarAlgEquiv
    (VonNeumannAlgebra.mem_commutant_iff.mp hm _ hs')
  have hy : (U₀ s).conjStarAlgEquiv (moved U₀ Y (-s)) = Y := by
    change moved U₀ (moved U₀ Y (-s)) s = _
    rw [← h.group.moved_add,add_neg_cancel,h.group.moved_zero]
  rw [map_mul,map_mul,hy] at he
  exact he

end Plate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end

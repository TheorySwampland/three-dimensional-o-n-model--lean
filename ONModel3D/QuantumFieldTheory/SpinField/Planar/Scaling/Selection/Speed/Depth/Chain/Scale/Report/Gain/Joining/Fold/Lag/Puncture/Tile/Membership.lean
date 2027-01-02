module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Point
import Mathlib.Tactic.Positivity

/-! The translated magnetic cells and both reference cells select the same continuous regions away from three mesh widths of each boundary. Use the original occurrence number throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

local notation "p" => Contact.marks b t j u
local notation "a₀" => Subtype.val (Signal.step F j)

theorem scale_pos (b : Book κ) (u : Words t) (n : Fin u.toList.length) :
    0 < scale b u n := by
  unfold scale
  rw [← Short.size_eq b.unit F.ratio.property]
  exact Subtype.property _

theorem scale_le (hτ : b.unit.val ≤ 1) (hu : Ready ε t j u) (n : Fin u.toList.length) :
    scale b u n ≤ F.period :=
  (Short.comparison b.unit hτ F.ratio.property (scene t) (u.toList.get n)).2.trans
    (hu.units _ (Multiset.mem_toList.mp (List.get_mem ..))).2

theorem main_agree (hu : Ready ε t j u) (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R)
    (ho : x ∉ band (origin t) R (3*a₀))
    (hi : ∀ n, x ∉ band (center u n) (scale b u n*δ) (3*a₀)) :
    x ∈ tiles a₀ (origin t) (Belt.main p δ (F.period^j*R)) ↔ x ∈ main b u δ R := by
  let c := address a₀ (origin t) x
  have ha := (Signal.step F j).property
  have hx : x ∈ piece a₀ (origin t) c := mem_piece.mpr rfl
  have h₁ := outer ha hx ho
  rw [show a₀⁻¹ = F.period^j from inv_inv _] at h₁
  have h₂ (i : Index p) :
      ((p).get i).2.1*δ < ‖c-((p).get i).1‖ ↔
        scale b u (Target.numbering b j u i)*δ < ‖x-center u (Target.numbering b j u i)‖ := by
    rw [Target.at_index hu i]
    let n := Target.numbering b j u i
    exact hole ha hδ hx (Collision.rounded_dist (Signal.step F j)
      (Signal.place F.ratio.val (scene t) (Target.atom u i)))
      (length_error ha (scale_pos b u n).le) (hi n)
  rw [mem_tiles,Belt.mem_main hδ.1 (mul_nonneg (pow_pos F.period_pos j).le hR)]
  refine and_congr h₁ ⟨?_,?_⟩
  · intro h n
    obtain ⟨i,rfl⟩ := (Target.numbering b j u).surjective n
    exact (h₂ i).mp (h i)
  exact fun h i => (h₂ i).mpr (h _)

theorem side_agree (hu : Ready ε t j u) (i : Index p)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R)
    (ho : x ∉ band 0 R (3*a₀))
    (h₀ : x ∉ band 0 (scale b u (Target.numbering b j u i)*δ) (3*a₀))
    (h₁ : x ∉ band (axis (scale b u (Target.numbering b j u i)))
      (scale b u (Target.numbering b j u i)*δ) (3*a₀)) :
    x ∈ tiles a₀ 0 (Belt.side ((p).get i).2.1 δ (F.period^j*R)) ↔
      x ∈ side (scale b u (Target.numbering b j u i)) δ R := by
  let c := address a₀ 0 x
  let n := Target.numbering b j u i
  have ha := (Signal.step F j).property
  have hx : x ∈ piece a₀ 0 c := mem_piece.mpr rfl
  have he := outer ha hx ho
  rw [show a₀⁻¹ = F.period^j from inv_inv _,sub_zero] at he
  have hd : |a₀*((p).get i).2.1-scale b u n| ≤ a₀ := by
    rw [Target.at_index hu i]
    exact length_error ha (scale_pos b u n).le
  have h₂ := hole ha hδ hx (j := 0) (y := 0) (by
    rw [point,map_zero,smul_zero,sub_zero,dist_self]
    exact ha.le) hd h₀
  rw [sub_zero,sub_zero] at h₂
  have h₃ := hole ha hδ hx (axis_error ha hd) hd h₁
  rw [mem_tiles,Belt.mem_side hδ.1 (mul_nonneg (pow_pos F.period_pos j).le hR)]
  exact and_congr he (and_congr h₂ h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Membership
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith

/-! One scale allowance works on every occupied cell and on the full continuous domain, including the thin layers where only one of the two selection rules holds. -/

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

variable {L U : ℝ}

local notation "a₀" => Subtype.val (Signal.step F j)
local notation "p₀" => Contact.marks b t j u

theorem main_bounds (hu : Ready ε t j u) (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R)
    (hL : ∀ n, L+3*a₀ ≤ scale b u n*δ) (hU : R+9*F.period+3*a₀ ≤ U)
    (hx : x ∈ main b u δ R ∪ tiles a₀ (origin t) (Belt.main p₀ δ (F.period^j*R))) :
    let c := address a₀ (origin t) x
    ‖x-origin t‖ ≤ U ∧ a₀*‖c‖ ≤ U ∧
      ∀ i : Index p₀, Bounds a₀ L U x (center u (Target.numbering b j u i)) c ((p₀).get i).1 := by
  intro c
  have ha : 0 < a₀ := (Signal.step F j).property
  have hc : x ∈ piece a₀ (origin t) c := mem_piece.mpr rfl
  have h₀ : ‖x-origin t‖ ≤ R ∨ ‖c‖ ≤ a₀⁻¹*R := by
    rcases hx with h|h
    · exact Or.inl h.1
    rw [mem_tiles,Belt.mem_main hδ.1 (mul_nonneg (pow_pos F.period_pos _).le hR)] at h
    rw [show a₀⁻¹ = F.period^j from inv_inv _]
    exact Or.inr h.1
  obtain ⟨hz,hz'⟩ := enclosure ha hc h₀
  have hh : R+a₀ ≤ U := by linarith only [ha,F.period_pos,hU]
  refine ⟨hz.trans hh,hz'.trans hh,fun i => ?_⟩
  let n := Target.numbering b j u i
  have hy : ‖center u n-origin t‖ ≤ 9*F.period :=
    (Collision.norm_le_radius _).trans
      (Signal.place_le t (Target.atom u i) (hu.safe.allowed _ (Target.atom_mem i)))
  have hr : |a₀*((p₀).get i).2.1-scale b u n| ≤ a₀ := by
    rw [Target.at_index hu i]
    exact length_error ha (scale_pos b u n).le
  refine separated ha hδ hc ?_ hr hz hy (hL n) hU ?_
  · rw [Target.at_index hu i]
    exact Collision.rounded_dist (Signal.step F j) (Signal.place F.ratio.val
      (scene t) (Target.atom u i))
  rcases hx with h|h
  · exact Or.inl (h.2 n)
  rw [mem_tiles,Belt.mem_main hδ.1 (mul_nonneg (pow_pos F.period_pos _).le hR)] at h
  exact Or.inr (h.2 i)

theorem side_bounds (hτ : b.unit.val ≤ 1) (hu : Ready ε t j u) (i : Index p₀)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 0 ≤ R)
    (hL : L+3*a₀ ≤ scale b u (Target.numbering b j u i)*δ)
    (hU : R+9*F.period+3*a₀ ≤ U)
    (hx : x ∈ side (scale b u (Target.numbering b j u i)) δ R ∪
      tiles a₀ 0 (Belt.side ((p₀).get i).2.1 δ (F.period^j*R))) :
    let c := address a₀ 0 x
    ‖x‖ ≤ U ∧ a₀*‖c‖ ≤ U ∧ Bounds a₀ L U x 0 c 0 ∧
      Bounds a₀ L U x (axis (scale b u (Target.numbering b j u i))) c
        (Survey.axis ((p₀).get i).2.1) := by
  intro c
  have ha : 0 < a₀ := (Signal.step F j).property
  have hc : x ∈ piece a₀ 0 c := mem_piece.mpr rfl
  let n := Target.numbering b j u i
  have hr : |a₀*((p₀).get i).2.1-scale b u n| ≤ a₀ := by
    rw [Target.at_index hu i]
    exact length_error ha (scale_pos b u n).le
  have h₀ : ‖x-(0:Point 2)‖ ≤ R ∨ ‖c‖ ≤ a₀⁻¹*R := by
    rw [sub_zero,show a₀⁻¹ = F.period^j from inv_inv _]
    rcases hx with h|h
    · exact Or.inl h.1
    rw [mem_tiles,Belt.mem_side hδ.1 (mul_nonneg (pow_pos F.period_pos _).le hR)] at h
    exact Or.inr h.1
  obtain ⟨hz,hz'⟩ := enclosure ha hc h₀
  have hh : R+a₀ ≤ U := by linarith only [ha,F.period_pos,hU]
  have hy : ‖axis (scale b u n)-0‖ ≤ 9*F.period := by
    rw [sub_zero]
    have h₁ := scale_pos b u n
    have h₂ := scale_le hτ hu n
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) F.period_pos.le)).mpr fun k => ?_
    by_cases hk : k = 0
    · subst k
      rw [axis,Pi.single_eq_same,Real.norm_of_nonneg h₁.le]
      linarith only [h₂,F.period_pos]
    rw [axis,Pi.single_eq_of_ne hk,norm_zero]
    exact mul_nonneg (by norm_num) F.period_pos.le
  refine ⟨by simpa only [sub_zero] using hz.trans hh,hz'.trans hh,?_,?_⟩
  · refine separated ha hδ hc ?_ hr hz ?_ hL hU ?_
    · rw [point,map_zero,smul_zero,sub_zero,dist_self]
      exact ha.le
    · rw [sub_zero,norm_zero]
      exact mul_nonneg (by norm_num) F.period_pos.le
    rw [sub_zero,sub_zero]
    rcases hx with h|h
    · exact Or.inl h.2.1
    rw [mem_tiles,Belt.mem_side hδ.1 (mul_nonneg (pow_pos F.period_pos _).le hR)] at h
    exact Or.inr h.2.1
  refine separated ha hδ hc (axis_error ha hr) hr hz hy hL hU ?_
  rcases hx with h|h
  · exact Or.inl h.2.2
  rw [mem_tiles,Belt.mem_side hδ.1 (mul_nonneg (pow_pos F.period_pos _).le hR)] at h
  exact Or.inr h.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end

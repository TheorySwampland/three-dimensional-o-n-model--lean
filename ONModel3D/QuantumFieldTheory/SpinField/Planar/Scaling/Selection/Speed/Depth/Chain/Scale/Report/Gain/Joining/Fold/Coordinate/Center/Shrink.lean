module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Inverse
import Mathlib.Tactic.Ring

/-! Dilate the interpolation parameter and the recovered series by the same scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

def shrink (a : ℝ) : Grade.Pair →ₗ[ℝ] Grade.Pair where
  toFun g := (PowerSeries.rescale a g.1,fun t => g.2 (a*t))
  map_add' g h := by
    apply Prod.ext
    · exact map_add _ _ _
    rfl
  map_smul' r g := by
    apply Prod.ext
    · change PowerSeries.rescale a (r • g.1) = r • PowerSeries.rescale a g.1
      ext n
      simp only [coeff_rescale,map_smul,smul_eq_mul]
      ring
    rfl

theorem shrink_basis (a : ℝ) (j i : ℕ) :
    shrink a (Grade.basis j i) = a^j • Grade.basis j i := by
  apply Prod.ext
  · ext n
    simp only [shrink,LinearMap.coe_mk,AddHom.coe_mk,Grade.basis,coeff_rescale,
      Prod.smul_fst,map_smul,smul_eq_mul,coeff_X_pow]
    split
    · subst n
      ring
    simp
  funext t
  change Grade.mono ((a*t)^j) i = a^j • Grade.mono (t^j) i
  rw [Grade.mono,Grade.mono,smul_eq_C_mul,mul_pow,map_mul,mul_assoc]

theorem shrink_span (a : ℝ) {x : Grade.Pair} (h : x ∈ Grade.span k) :
    shrink a x ∈ Grade.span k := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,i,hl,hu,rfl⟩ := hx
    rw [shrink_basis]
    exact (Grade.span k).smul_mem _ (Grade.generator hl hu)
  | zero => rw [map_zero]; exact (Grade.span k).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Grade.span k).add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact (Grade.span k).smul_mem _ hx

theorem shrink_link {g : Direction} {G : ℝ → Direction} (h : Grade.linked k (g,G)) (a : ℝ) :
    Grade.linked k (PowerSeries.rescale a g,fun t => G (a*t)) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨_,shrink_span a hx,fun i hi => ⟨?_,fun t => (he i hi).2 (a*t)⟩⟩
  change coeff i (PowerSeries.rescale a g) = coeff i (PowerSeries.rescale a x.1)
  rw [coeff_rescale,coeff_rescale,(show coeff i g = coeff i x.1 from (he i hi).1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end

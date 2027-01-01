module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Vector
import Mathlib.Tactic.Linarith

/-! Transport an annular integral by an affine dilation, cancelling the cubic volume factor pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical

variable {J E : Type} [CommRing J] [Algebra ℝ J] [CommRing E] [Algebra ℝ E]
    {f g : Vector → J} {w v : J} {s t : Set Vector}

theorem transport (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x : Vector) {r : ℝ} (hr : 0 < r)
    (hm : ∀ z, x + r • z ∈ t ↔ z ∈ s)
    (hf : Total s f v) (h : ∀ z ∈ s, r^3 • g (x+r • z) = f z) :
    Total t g v := by
  intro μ
  let F := s.indicator (fun z => μ (f z))
  let G := t.indicator (fun y => μ (g y))
  have he (z) : r^3 * G (x + r • z) = F z := by
    by_cases hz : z ∈ s
    · unfold F G
      rw [Set.indicator_of_mem ((hm z).mpr hz),Set.indicator_of_mem hz,
        ← smul_eq_mul,← map_smul,h _ hz]
    exact (congrArg (r^3 * ·) (Set.indicator_of_notMem ((hm z).not.mpr hz) _)).trans
      ((mul_zero _).trans (Set.indicator_of_notMem hz _).symm)
  constructor
  · have h₀ : Integrable F := (integrable_indicator_iff hs).mpr (hf μ).1
    have h₁ : Integrable (fun z => G (x+r • z)) := by
      have eq : (fun z => G (x+r • z)) = fun z => (r^3)⁻¹ * F z := by
        funext z
        rw [← he,inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]
      rw [eq]
      exact h₀.const_mul _
    have h₂ : Integrable (fun z => G (x+z)) :=
      (integrable_comp_smul_iff volume _ hr.ne').mp h₁
    have h₃ := (measurePreserving_add_left volume (-x)).integrable_comp_of_integrable h₂
    apply (integrable_indicator_iff ht).mp
    simpa only [Function.comp_def,add_neg_cancel_left] using h₃
  rw [(hf μ).2,← integral_indicator hs,← integral_indicator ht,integral_shift_scale G x hr,
    smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => (he z).symm)

theorem translate {r : ℝ} (hr : 0 < r) (x : Vector) (a b : ℝ)
    (hf : Total (band 0 a b) f v) (h : ∀ z, r^3 • g (x+r • z) = f z) :
    Total (band x (r*a) (r*b)) g v := by
  refine transport (band_measurable ..) (band_measurable ..) x hr ?_ hf (fun z _ => h z)
  intro z
  simp only [band,Set.mem_ofPred_eq,add_sub_cancel_left,sub_zero,radius_smul hr.le,
    mul_le_mul_iff_right₀ hr,mul_lt_mul_iff_right₀ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end

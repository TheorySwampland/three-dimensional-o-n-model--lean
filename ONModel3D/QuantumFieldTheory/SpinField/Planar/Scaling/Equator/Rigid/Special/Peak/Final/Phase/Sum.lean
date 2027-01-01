module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite lattice sum over phases becomes an ordinary
spatial integral with the same cutoff read at the nearest site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

open StatisticalMechanics

def test (F : Frame) (L : ℝ) (x : Point 2) := cut L (F.position (index F x))

theorem partition (F : Frame) (hL : 0 < L) {f : Point 2 → ℝ} (hf : Continuous f) :
    Integrable (fun x => test F L x * f x) ∧
    (∫ x, test F L x * f x) =
      ∫ y in cube, ∑ z ∈ box (F.extent L), F.clip L z * f (offset F y + F.position z) := by
  let g (z : Site) := fun x => cut L (F.position z) * (square F z).indicator f x
  let T := box (F.extent L)
  have hi (z : Site) (_ : z ∈ T) : Integrable (g z) := by
    have hh : square F z ⊆ Metric.closedBall (F.position z) (exp (-F.t)) := by
      intro x hx
      change index F x = z at hx
      rw [Metric.mem_closedBall,dist_eq_norm,← hx]
      exact index_near F x
    exact ((integrable_indicator_iff (square_measurable F z)).mpr
      ((hf.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set hh)).const_mul _
  have he : (fun x => test F L x * f x) = fun x => ∑ z ∈ T, g z x := by
    funext x
    rw [Finset.sum_eq_single (index F x)]
    · dsimp only [g,test]
      rw [indicator_of_mem (show x ∈ square F (index F x) from rfl)]
    · intro z _ hz
      dsimp only [g]
      rw [indicator_of_notMem (show x ∉ square F z from Ne.symm hz),mul_zero]
    · intro hz
      have hh := (F.clip_cut hL).support _ hz
      rw [Frame.clip] at hh
      dsimp only [g]
      rw [(mul_eq_zero.mp hh).resolve_right (by positivity),zero_mul]
  have hr (z : Site) (_ : z ∈ T) :
      IntegrableOn (fun y => F.clip L z*f (offset F y + F.position z)) cube := by
    have hc : Continuous (fun y => F.clip L z*f (offset F y + F.position z)) :=
      continuous_const.mul (hf.comp ((continuous_id.const_smul (exp (-F.t))).add continuous_const))
    exact hc.continuousOn.integrableOn_compact compact_cube
  rw [he]
  refine ⟨integrable_finsetSum T hi,?_⟩
  rw [integral_finsetSum T hi,integral_finsetSum T hr]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [g]
  rw [integral_const_mul,integral_const_mul,integral_indicator (square_measurable F z),
    ← average,Frame.clip,mul_assoc]

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

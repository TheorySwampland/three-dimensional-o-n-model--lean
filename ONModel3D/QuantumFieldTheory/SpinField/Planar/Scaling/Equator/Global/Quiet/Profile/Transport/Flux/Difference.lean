module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Axis.Stream
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the derivative of a measured velocity by one
lattice difference. The bound uses only its second derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}

variable {h : ℝ}

private noncomputable def slope (h : ℝ) (i : Fin 3) (f : Point 2 → ℝ) (x : Point 2) :=
  (h⁻¹/2) * (f (x + h • (Pi.single i 1 : Point 2)) - f (x - h • (Pi.single i 1 : Point 2)))

private theorem slope_value (hh : 0 < h) (i : Fin 3) (x : Point 2)
    {f f' : Point 2 → ℝ} (hd : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => f (x + u • (Pi.single i 1 : Point 2)))
        (f' (x + t • (Pi.single i 1 : Point 2))) t) :
    ∃ y, ‖y - x‖ ≤ h ∧ slope h i f x = f' y := by
  let e : Point 2 := Pi.single i 1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => f (x + u • e))
    (fun u => f' (x + u • e)) (by linarith : -h < h)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨x + t • e,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,show ‖e‖ = 1 by simp [e,Pi.norm_single],
      mul_one,Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  rw [he,slope,neg_smul,← sub_eq_add_neg,show h - -h = 2*h by ring]
  unfold e
  ring

private theorem line (g : RealTest) (i : Fin 3) (x : Point 2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => g (x + u • (Pi.single i 1 : Point 2)))
      (axisDerivative i g (x + t • (Pi.single i 1 : Point 2))) t := by
  have hs : HasDerivAt (fun u : ℝ => x + u • (Pi.single i 1 : Point 2)) (Pi.single i 1) t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (Pi.single i 1 : Point 2)).const_add x
  exact g.differentiableAt.hasFDerivAt.comp_hasDerivAt t hs

private theorem sampled (a : Spacing) (f : Point 2 → ℝ) (i : Fin 3) :
    diff a i (f ∘ Stress.position a) = slope a.val i f ∘ Stress.position a := by
  funext z
  simp only [diff,slope,Function.comp_apply,(Lattice.position_step a z i).1,(Lattice.position_step a z i).2]

theorem first_bound (hn : 0 < n) (g : RealTest)
    (hg : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K) (i : Fin 3) (z : Site) :
    |diff (mesh n) i (g ∘ Stress.position (mesh n)) z -
      axisDerivative i g (Stress.position (mesh n) z)| ≤ K * (n:ℝ)⁻¹ := by
  let x := Stress.position (mesh n) z
  let H := axisDerivative i g
  obtain ⟨y,hy,he⟩ := slope_value (mesh n).property i x (f' := H) (line g i x)
  have hd (p : Point 2) : ‖fderiv ℝ H p‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact (Stokes.axis_bound g i 1 p).trans (hg p)
  have hl := (convex_univ (𝕜 := ℝ) (E := Point 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => H.differentiableAt (x := p)) (fun p _ => hd p) (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_eq_abs] at hl
  rw [sampled,Function.comp_apply,he]
  rw [mesh_val hn] at hy
  exact hl.trans (mul_le_mul_of_nonneg_left hy ((norm_nonneg _).trans (hg x)))

def Stream.Control (s : Stream i) (K : ℝ) : Prop :=
  ∀ j x, |Stokes.velocity s.P j x| ≤ K ∧ ‖iteratedFDeriv ℝ 2 (Stokes.velocity s.P j) x‖ ≤ K

theorem stream_bound : ∃ K > (0:ℝ), ∀ i, (stream i).Control K := by
  let V (i j : Fin 3) := Stokes.velocity (stream i).P j
  let B (i j : Fin 3) := SchwartzMap.seminorm ℝ 0 0 (V i j) + SchwartzMap.seminorm ℝ 0 2 (V i j)
  have hb (i j) : 0 ≤ B i j := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hs : 0 ≤ ∑ i, ∑ j, B i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j
  refine ⟨1 + ∑ i, ∑ j, B i j,by positivity,?_⟩
  intro i j x
  have he : B i j ≤ 1 + ∑ i, ∑ j, B i j :=
    (Finset.single_le_sum (f := B i) (fun _ _ => hb i _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, B i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hb _ _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  rw [← Real.norm_eq_abs]
  exact ⟨(SchwartzMap.norm_le_seminorm ℝ (V i j) x).trans
      ((le_add_of_nonneg_right (apply_nonneg _ _)).trans he),
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (V i j) 2 x).trans
      ((le_add_of_nonneg_left (apply_nonneg _ _)).trans he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end

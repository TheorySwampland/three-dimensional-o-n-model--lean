module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Bound
import Mathlib.Tactic.Positivity

/-! Average a fixed integrable reference function
against the translated sensor. The order of integration is
changed only for this reference and for the majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

variable {f : Point 2 → ℝ}

def average (h t : ℝ) (f : Point 2 → ℝ) (c : Point 2) :=
  ∫ y, Pole.sensor h t c y * f y

theorem sensor_swap (h t : ℝ) (c y : Point 2) :
    Pole.sensor h t c y = Pole.sensor h t y c := by
  rw [Pole.sensor,Pole.sensor,add_comm y c]

theorem transform (hh : 0 < h) (t : ℝ) (hf : Integrable f) :
    Integrable (average h t f) ∧
    (∫ c, average h t f c) = exp (3*t)*(∫ y, f y) := by
  let g := fun p : Point 2 × Point 2 => Pole.sensor h t p.1 p.2 * f p.2
  have hs : Continuous (fun p : Point 2 × Point 2 => Pole.sensor h t p.1 p.2) :=
    (Equator.Quiet.Profile.Insertion.kernel_smooth h).continuous.comp
      ((continuous_snd.add continuous_fst).const_smul (exp (-t)))
  have hm : AEStronglyMeasurable g (volume.prod volume) :=
    hs.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hi : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff' hm).mpr ⟨.of_forall fun y => ?_,?_⟩
    · exact ((Rim.integrable hh t y).mul_const (f y)).congr
        (.of_forall fun c => congrArg (· * f y) (sensor_swap h t y c))
    refine (hf.norm.const_mul (exp (3*t))).congr (.of_forall fun y => ?_)
    simp only [← Rim.mass hh t y,← integral_mul_const]
    refine integral_congr_ae (.of_forall fun c => ?_)
    change _ = ‖Pole.sensor h t c y*f y‖
    rw [norm_mul,sensor_swap h t c y,Real.norm_of_nonneg (show 0 ≤ Pole.sensor h t y c from
      kernel_nonneg hh _)]
  refine ⟨hi.integral_prod_left,?_⟩
  unfold average
  rw [integral_integral_swap hi,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [← Rim.mass hh t y,← integral_mul_const]
  exact integral_congr_ae (.of_forall fun c => congrArg (· * f y) (sensor_swap h t c y))

theorem test_bound (hh : 0 < h) (t : ℝ) (c : Point 2) (hf : Integrable f) :
    Integrable (fun y => Pole.sensor h t c y * f y) := by
  obtain ⟨K,hK⟩ := (Equator.Quiet.Profile.Insertion.kernel_compact hh).isCompact.exists_bound_of_continuousOn
    (Equator.Quiet.Profile.Insertion.kernel_smooth h).continuous.continuousOn
  refine hf.bdd_mul (c := max 0 K) (Phase.sensor h t c).aestronglyMeasurable (.of_forall fun y => ?_)
  by_cases he : Pole.sensor h t c y = 0
  · rw [he,norm_zero]
    exact le_max_left ..
  exact (hK (exp (-t) • (y+c)) (subset_tsupport _ he)).trans (le_max_right ..)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey

/-! The change of a survey in total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior Height.Distance Height.Endpoint
open Chain.Table (affineCost affineCost_bound)

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

theorem rowDistance_mean (hν : Row β ν) (hr : 1 ≤ r)
    (a : Bool) (ω : Sample) (k : Nets.Label) {d : ℝ}
    (h : N.SpinTV W ν r a ω k d) (j : ↥(N.patch ω k)) (b : Axis) :
    (∫ η, (Nets.rowDistance β N) W ν r ω k a (Height.level N.k N.D η) j b
      ∂Height.law.toMeasure) ≤ d := by
  have hi : Integrable (fun η => (Nets.rowDistance β N) W ν r ω k a (Height.level N.k N.D η) j b)
      Height.law.toMeasure :=
    Height.Distance.distance_integrable ν r (N.insertEquiv ω k)
      (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k))
      N.k N.D j b
  rcases h j with ⟨A,ha,hh⟩ | ⟨A,B,ha,hb,hh⟩
  · have hu := (N.layer_tv_test W ν r ω k a (insert k (N.patch ω k)) A (cubeWall r)).integrable
      Height.law.toMeasure
    have hv := (N.layer_tv_test W ν r ω k a (N.patch ω k) A (cubeWall r)).integrable
      Height.law.toMeasure
    rw [← integral_add hu hv] at hh
    exact (integral_mono hi (hu.add hv) (fun _ => (Nets.row_wall N) W ν r ω k a hν hr _ j b ha)).trans hh
  · have hu := (N.layer_tv_test W ν r ω k a (N.patch ω k) A B).integrable Height.law.toMeasure
    exact (integral_mono hi hu (fun _ => (Nets.row_erase N) W ν r ω k a _ j b ha hb)).trans hh

theorem affineChange_height_tv (p : Part) (hν : Row β ν)
    (hr : 1 ≤ r) (hc : N.Comparable) (a : Bool) (ω : Sample) (k : Nets.Label)
    {d : ℝ} (hd : 0 ≤ d) (h : N.SpinTV W ν r a ω k d) :
    (∫ η, (Nets.affineChange β N) W ν r p (replaceHeight a ω η) k ∂Height.law.toMeasure) ≤
      9 * (capacity N.k * 5 ^ 3) * 500 * N.depth k.1 ^ 4 * d := by
  simp_rw [(Nets.affineChange_replaceHeight N)]
  let f (η : Height.Label) := (Nets.rowDistance β N) W ν r ω k a (Height.level N.k N.D η)
  let U := N.patchTable W ν r ω k
  change (∫ η, Chain.Table.affineCost U.pos (polarization p) (f η) ∂Height.law.toMeasure) ≤ _
  have hi (j : ↥(N.patch ω k)) (b : Fin 3) :
      Integrable (fun η => f η j (0,b)) Height.law.toMeasure :=
    Height.Distance.distance_integrable ν r (N.insertEquiv ω k)
      (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k))
      N.k N.D j (0,b)
  rw [average_cost _ _ (q := f) hi]
  have hs : N.patch ω k ⊆ insert k (N.patch ω k) := Finset.subset_insert _ _
  have h₀ := zero_le_one.trans (N.depth_one k.1)
  have hp : ∀ j, ‖U.pos j‖ ≤ 500 * N.depth k.1 :=
    N.survey_pos W ν r hs U.root
  have hu := Chain.Table.affineCost_bound p (d := fun j b => ∫ η, f η j b ∂Height.law.toMeasure)
    hp hd (fun j b => (Nets.rowDistance_mean N) W ν r hν hr a ω k h j (0,b))
  refine hu.trans (le_trans (b := 9 * (capacity N.k * 5 ^ 3 * N.depth k.1 ^ 3) *
    (500 * N.depth k.1) * d) ?_ (le_of_eq ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Grid.card_le_dimension _).trans (N.patch_dimension hc hs)) (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 500 * N.depth k.1)) hd
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end

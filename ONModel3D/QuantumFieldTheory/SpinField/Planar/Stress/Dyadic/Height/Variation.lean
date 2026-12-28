module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Removal

/-! # Physical response controlled by the two conditional spin windows

The inequalities concern the original stationary Gaussian plans. The
information inputs are distances of actual posterior spin patterns
under the retained tables, averaged over one refreshed height field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior Height.Distance Height.Endpoint
open Chain.Table (affineCost affineCost_bound)

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)

theorem rowDistance_mean (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (a : Bool) (ω : Sample) (k : Label) {d : ℝ}
    (h : N.SpinTV W ν r a ω k d) (j : ↥(N.patch ω k)) (b : Axis) :
    (∫ η, N.rowDistance W ν r ω k a (Height.level N.k N.D η) j b
      ∂Height.law.toMeasure) ≤ d := by
  have hi : Integrable (fun η => N.rowDistance W ν r ω k a (Height.level N.k N.D η) j b)
      Height.law.toMeasure :=
    distance_integrable ν r (N.insertEquiv ω k)
      (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k))
      N.k N.D j b
  rcases h j with ⟨A,ha,hh⟩ | ⟨A,B,ha,hb,hh⟩
  · have hu := (N.layer_tv_test W ν r ω k a (insert k (N.patch ω k)) A (cubeWall r)).integrable
      Height.law.toMeasure
    have hv := (N.layer_tv_test W ν r ω k a (N.patch ω k) A (cubeWall r)).integrable
      Height.law.toMeasure
    rw [← integral_add hu hv] at hh
    exact (integral_mono hi (hu.add hv) (fun _ => N.row_wall W ν r ω k a hν hr _ j b ha)).trans hh
  · have hu := (N.layer_tv_test W ν r ω k a (N.patch ω k) A B).integrable Height.law.toMeasure
    exact (integral_mono hi hu (fun _ => N.row_erase W ν r ω k a _ j b ha hb)).trans hh

theorem affineChange_height_tv (p : Part) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hc : N.Comparable) (a : Bool) (ω : Sample) (k : Label)
    {d : ℝ} (hd : 0 ≤ d) (h : N.SpinTV W ν r a ω k d) :
    (∫ η, N.affineChange W ν r p (replaceHeight a ω η) k ∂Height.law.toMeasure) ≤
      9 * (capacity N.k * 5 ^ 3) * 500 * N.depth k.1 ^ 4 * d := by
  simp_rw [N.affineChange_replaceHeight]
  let f (η : Height.Label) := N.rowDistance W ν r ω k a (Height.level N.k N.D η)
  let U := N.patchTable W ν r ω k
  change (∫ η, affineCost U.pos (polarization p) (f η) ∂Height.law.toMeasure) ≤ _
  have hi (j : ↥(N.patch ω k)) (b : Fin 3) :
      Integrable (fun η => f η j (0,b)) Height.law.toMeasure :=
    distance_integrable ν r (N.insertEquiv ω k)
      (N.family W ν r ω k a (insert k (N.patch ω k))) (N.family W ν r ω k a (N.patch ω k))
      N.k N.D j (0,b)
  rw [average_cost _ _ (q := f) hi]
  have hs : N.patch ω k ⊆ insert k (N.patch ω k) := Finset.subset_insert _ _
  have h₀ := zero_le_one.trans (N.depth_one k.1)
  have hp : ∀ j, ‖U.pos j‖ ≤ 500 * N.depth k.1 :=
    N.survey_pos W ν r hs U.root
  have hu := affineCost_bound p (d := fun j b => ∫ η, f η j b ∂Height.law.toMeasure)
    hp hd (fun j b => N.rowDistance_mean W ν r hν hr a ω k h j (0,b))
  refine hu.trans (le_trans (b := 9 * (capacity N.k * 5 ^ 3 * N.depth k.1 ^ 3) *
    (500 * N.depth k.1) * d) ?_ (le_of_eq ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Grid.card_le_dimension _).trans (N.patch_dimension hc hs)) (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 500 * N.depth k.1)) hd
  · ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end

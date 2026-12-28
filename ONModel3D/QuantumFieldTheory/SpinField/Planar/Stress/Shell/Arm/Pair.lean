module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Template

/-!
# Two one-arm bounds for an antipodal pair

The open cube of radius R about each endpoint excludes the contact
plane. The closed neighborhood of one open cube therefore misses the
other. Both conditional means are evaluated at the same radius R.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

theorem disjoint (hr : 0 < r) {i : Fin 3} (hx : x i = (r : ℤ)) :
    Disjoint (neighborhood (move x (box (r - 1)))) (move (-x) (box (r - 1))) := by
  refine Finset.disjoint_left.mpr fun y hy hx' => ?_
  have hn := XY.Current.Packing.neighborhood_move_subset x _ hy
  obtain ⟨a, ha, ha'⟩ := Finset.mem_map.mp hn
  obtain ⟨b, hb, hb'⟩ := Finset.mem_map.mp hx'
  change x + a = y at ha'
  change -x + b = y at hb'
  have hm : a ∈ box r := Cut.box_subset (by omega) (Activation.neighborhood_box _ ha)
  have hl := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i)).1
  have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i)).2
  have he := congrFun (ha'.trans hb'.symm) i
  simp only [Pi.add_apply, Pi.neg_apply, hx] at he
  omega

theorem endpoint (hr : 0 < r) (hx : x ∈ box r) {i : Fin 3} (hi : x i = (r : ℤ))
    {n : ℕ} (hn : 2 * r ≤ n) (j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage (box (n - 1)) (fun τ => (τ x).val j * (τ (-x)).val j) σ| ≤
      arm betaChi (box (r - 1)) 0 ^ 2 := by
  have hx' : -x ∈ box r := mem_box_norm.mpr (by rw [norm_neg]; exact mem_box_norm.mp hx)
  have hm : r + (r - 1) ≤ n - 1 := by omega
  have h := two (move_subset hx hm) (move_subset hx' hm) (disjoint hr hi)
    (center _ _) (center _ _) j j σ
  simpa only [arm_translate, sq] using h

theorem offset_prediction (hr : 0 < r) {n : ℕ} (hn : 2 * r ≤ n)
    (j : Fin 3) (s : Bool) (i : Fin 2) :
    prediction (fun σ => (σ (offset r j s)).val i * (σ (-(offset r j s))).val i) n ≤
      arm betaChi (box (r - 1)) 0 ^ 2 := by
  have hne : (axes j).1 ≠ (axes j).2 :=
    (show ∀ j : Fin 3, (axes j).1 ≠ (axes j).2 by decide) j
  have he : offset r j s (axes j).1 = ↑r := by simp [offset, hne]
  have hb := (coordinate_bounded (offset r j s) i).mul (coordinate_bounded (-(offset r j s)) i)
  rw [prediction_wall hb.1]
  have hi := (hb.gibbsAverage (box (n - 1))).integrable (freeCube n)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const _) (endpoint hr (offset_mem_box r j s) he hn i)

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end

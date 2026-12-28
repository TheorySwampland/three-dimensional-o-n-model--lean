module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# The outer cut with an inner hole already removed

The observed region extends all the way to the hole. The only interface
with the rest of the graph is the outermost layer of the retained cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Arm

open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open WallGate WallGate.Angle LayerBridge.Twist
open NonGaussian.Threshold (betaChi_pos)

variable {t L n : ℕ}

theorem window_mono (t : ℕ) (h : L ≤ n) : window t L ⊆ window t n :=
  Finset.sdiff_subset_sdiff (box_le_box h) (Finset.Subset.refl _)

theorem window_wall (ht : 4 * t < L) : cubeWall L ⊆ window t L :=
  Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_le_box (by omega))

theorem collar_family (ht : 4 * t < L) (hn : 4 * L ≤ n) :
    Family (window t n) (fun _ : Unit => window t (4 * L))
      (fun _ => window t L) (fun _ => cubeWall (4 * L)) := by
  refine ⟨fun _ => window_mono t hn, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ => window_mono t (by omega), fun _ => window_wall (by omega),
    fun _ => (cube_disjoint (by omega)).mono_left Finset.sdiff_subset, ?_⟩
  intro _ x hx
  obtain ⟨hx, hn⟩ := Finset.mem_inter.mp hx
  have he : neighborhood (window t (4 * L) \ cubeWall (4 * L)) ⊆
      neighborhood (box (4 * L) \ cubeWall (4 * L)) := by
    have h : window t (4 * L) \ cubeWall (4 * L) ⊆ box (4 * L) \ cubeWall (4 * L) :=
      Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl _)
    exact Finset.union_subset_union h (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono h)) (Finset.image_mono _ (incident_mono h)))
  exact Finset.mem_sdiff.mpr ⟨cube_inside (by omega) (he hx), (Finset.mem_sdiff.mp hn).2⟩

theorem collar_separates (ht : 4 * t < L) (hn : 4 * L ≤ n) (o : ↥(window t n)) :
    let Ω := window t n
    let D := window t (4 * L)
    let T := cubeWall (4 * L)
    Separates (first o) (last o) (XY.freeCoupling betaChi Ω Ω) (XY.freeCoupling betaChi D Ω)
      (region Ω (window t L)) (region Ω (D \ T)) (region Ω T) := by
  have hu (U : Finset Site) : unionOf (fun _ : Unit => U) = U := by
    ext x
    simp
  have he : retained betaChi (window t n) (fun _ : Unit => window t (4 * L)) =
      XY.freeCoupling betaChi (window t (4 * L)) (window t n) := by
    funext e
    simp [retained]
  simpa only [hu, he] using (collar_family ht hn).separates betaChi_pos.le o

theorem collar_cost (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t L : ℕ, 4 * t < L →
      Cost betaChi (window t (4 * L)) (window t L) (cubeWall (4 * L)) C := by
  obtain ⟨C, _, hc⟩ := uniformCross_inner_all h
  refine ⟨Real.exp (2 * C), Real.exp_pos _, fun t L ht => ?_⟩
  have hd := cube_disjoint (by omega : 0 < L)
  have hm : UniformCross (window t (4 * L)) (window t L) (cubeWall (4 * L)) C := by
    intro w hw
    refine le_trans ?_ (hc L (by omega) w hw)
    refine latticeCross_mono Finset.sdiff_subset (supported_nonneg _ _ hw.le)
      (supported_nonneg _ _ hw.le) (supported_nonneg _ _ hw.le) (supported_nonneg _ _ hw.le)
      (supported_disjoint _ (fun _ hx => Finset.disjoint_left.mp hd hx)) ?_ (fun _ => le_rfl)
    exact fun x => supported_mono Finset.sdiff_subset hw.le x
  exact hm.cost (hd.mono_left Finset.sdiff_subset)

theorem collar_pin (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t L n : ℕ, 4 * t < L → 4 * L ≤ n → ∀ o : ↥(window t n),
      PinBound (induced betaChi o (window t (4 * L))) (region (window t n) (window t L))
        (region (window t n) (cubeWall (4 * L))) C := by
  obtain ⟨C, hC, hc⟩ := collar_cost h
  exact ⟨C, hC, fun t L n ht hn o => (hc t L ht).pinBound o (window_mono t hn)⟩

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end

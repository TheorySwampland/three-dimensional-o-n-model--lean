module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# The retained graph around a hole

The observation occupies an outer annulus up to the free boundary.
Its interface with the unobserved collar is the first wall outside
the smaller excluded cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner

open Construction Construction.WallGate Construction.WallGate.Angle
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian
open NonGaussian.Threshold (betaChi_pos)

variable {b t n : ℕ}

theorem subset (hb : t ≤ b) (n : ℕ) : window b n ⊆ window t n :=
  Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_le_box (by omega))

theorem disjoint (ht : 0 < t) (hb : 2*t ≤ b) (n : ℕ) :
    Disjoint (window b n) (cubeWall (4*t+1)) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (box_le_box (by omega) (Finset.mem_sdiff.mp hy).1)

theorem family (ht : 0 < t) (hb : 2*t ≤ b) (hn : 4*b < n) :
    Family (box n) (fun _ : Unit => window t n)
      (fun _ => window b n) (fun _ => cubeWall (4*t+1)) :=
  ⟨fun _ => Finset.sdiff_subset, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ => subset (by omega) _, fun _ =>
      (window_wall (by omega)).trans (window_mono _ (by omega)),
    fun _ => disjoint ht hb _, fun _ => outside_inside _ _⟩

theorem separates (ht : 0 < t) (hb : 2*t ≤ b) (hn : 4*b < n) (o : ↥(box n)) :
    let D := window t n
    let T := cubeWall (4*t+1)
    Separates (first o) (last o) (XY.freeCoupling betaChi (box n) (box n))
      (XY.freeCoupling betaChi D (box n)) (region (box n) (window b n))
      (region (box n) (D \ T)) (region (box n) T) := by
  have hu (U : Finset Site) : unionOf (fun _ : Unit => U) = U := by
    ext x
    simp
  have he : retained betaChi (box n) (fun _ : Unit => window t n) =
      XY.freeCoupling betaChi (window t n) (box n) := by
    funext e
    simp [retained]
  simpa only [hu, he] using (family ht hb hn).separates betaChi_pos.le o

theorem pin (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b n : ℕ, 0 < t → 2*t ≤ b → ∀ o : ↥(box n),
      PinBound (induced betaChi o (window t n)) (region (box n) (window b n))
        (region (box n) (cubeWall (4*t+1))) C := by
  obtain ⟨C, _, hc⟩ := uniformCross_inner_all h
  refine ⟨Real.exp (2 * (125 * C)), Real.exp_pos _, fun t b n ht hb o => ?_⟩
  have hu := uniformCross_annulus ht (hc t ht) (window t n) (window b n)
    (fun _ hx h => (Finset.mem_sdiff.mp hx).2 (box_le_box (by omega) h))
  exact (hu.cost (disjoint ht hb n)).pinBound o Finset.sdiff_subset

theorem boundary (t b : ℕ) (o : ↥(box n)) :
    Boundary (region (box n) (window b n)) (first o) (last o)
      (XY.freeCoupling betaChi (window t n) (box n)) (region (box n) (cubeWall (4*b+1))) := by
  intro e he hc
  have hd : e.val.1 ∈ window t n ∧ target e.val ∈ window t n :=
    of_not_not fun h => he (ite_eq_right h)
  have hx := (Finset.mem_sdiff.mp hd.1).1
  have hy := (Finset.mem_sdiff.mp hd.2).1
  simp only [mem_region, first, last, index_val o hx, index_val o hy, cubeWall,
    Nat.add_sub_cancel] at hc ⊢
  constructor
  · intro h
    have hi : e.val ∈ incidentBonds (box (4*b)) :=
      mem_incident.mpr (.inr (of_not_not fun f => hc ⟨h, Finset.mem_sdiff.mpr ⟨hy, f⟩⟩))
    exact Finset.mem_sdiff.mpr ⟨Critical.Activation.neighborhood_box _ (endpoints_mem hi).1,
      (Finset.mem_sdiff.mp h).2⟩
  · intro h
    have hi : e.val ∈ incidentBonds (box (4*b)) :=
      mem_incident.mpr (.inl (of_not_not fun f => hc ⟨Finset.mem_sdiff.mpr ⟨hx, f⟩, h⟩))
    exact Finset.mem_sdiff.mpr ⟨Critical.Activation.neighborhood_box _ (endpoints_mem hi).2,
      (Finset.mem_sdiff.mp h).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner
end

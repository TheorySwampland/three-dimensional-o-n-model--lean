module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# From transverse estimates to a pinning cost on the lattice

The two fields are allowed to live on subsets of a larger set of
sites. The same constant works for all smaller nonnegative couplings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {D S T : Finset Site} {C b : ℝ}

theorem pinField_region (D S : Finset Site) (t : ℝ) :
    pinField (region D S) t = supported D S t := by
  funext x
  simp only [pinField, mem_region, supported]

theorem UniformCross.pinBound_le (h : UniformCross D S T C)
    (hd : Disjoint S T) (hb : 0 ≤ b) (hb' : b ≤ betaChi) :
    PinBound (graphWeight (start D) (stop D) (fun _ => b))
      (region D S) (region D T) (Real.exp (2 * C)) := by
  apply pinBound_of_cross (fun _ => hb) (region_disjoint hd)
  intro t ht
  rw [pinField_region, pinField_region]
  have hp (U : Finset Site) : 0 ≤ supported D U t := by
    intro x
    change 0 ≤ if x.val ∈ U then t else 0
    split <;> positivity
  have hm (x : ↥D) : supported D S t x * supported D T t x = 0 := by
    by_cases hs : x.val ∈ S
    · simp [supported, Finset.disjoint_left.mp hd hs]
    · simp [supported, hs]
  exact (cross_mono (start D) (stop D) (J := fun _ => b) (J' := fun _ => betaChi)
    (fun _ => hb) (fun _ => hb') (hp S) (hp T) le_rfl le_rfl hm).trans (h t ht)

theorem freeGraph_eq (D : Finset Site) (hb : 0 ≤ b) :
    graphWeight (start D) (stop D) (fun _ => b) =
      XY.angleWeight (Bridge.freeGraph hb D).charge (fun _ => b) 1 := by
  rw [graphWeight_eq]
  rfl

private theorem lattice_partition (hb : 0 ≤ b) (z : ↥D → Circle) (a : Circle)
    (hs : ∀ i ∈ region D S, z i = 1) (ht : ∀ i ∈ region D T, z i = a) :
    pinned (region D S ∪ region D T) (graphWeight (start D) (stop D) (fun _ => b)) z =
      WallGate.partition b D S T a := by
  rw [pinned, ← (XY.points_preserving ↥D).integral_comp (XY.points ↥D).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [fixAngles_eq z a hs ht, freeGraph_eq D hb]
  exact Stiffness.PlaneSum.freeGraph_weight hb D _

theorem UniformCross.cost_le (h : UniformCross D S T C) (hd : Disjoint S T)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) :
    Cost b D S T (Real.exp (2 * C)) := by
  let z : ↥D → Circle := fun x => if x.val ∈ T then quarter else 1
  have hs (i : ↥D) (hi : i ∈ region D S) : z i = 1 :=
    ite_eq_right (Finset.disjoint_left.mp hd (mem_region.mp hi))
  have ht (i : ↥D) (hi : i ∈ region D T) : z i = quarter := ite_eq_left (mem_region.mp hi)
  have hp := h.pinBound_le hd hb hb' z hs ht
  rw [lattice_partition (S := S) (T := T) hb 1 1 (fun _ _ => rfl) (fun _ _ => rfl),
    lattice_partition hb z quarter hs ht] at hp
  exact hp

theorem UniformCross.cost (h : UniformCross D S T C) (hd : Disjoint S T) :
    Cost betaChi D S T (Real.exp (2 * C)) :=
  h.cost_le hd NonGaussian.Threshold.betaChi_pos.le le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end

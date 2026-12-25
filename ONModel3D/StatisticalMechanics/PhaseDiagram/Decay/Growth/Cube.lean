module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Small cubes around axis points, and the sum of the three-point function over the
ends in two cubes, twoplane/regular.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open Tensor (shell)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

/-- The cube of half-width `δ` around `c`. -/
def cube (c : Site) (δ : ℕ) : Finset Site := (box δ).map (Equiv.addLeft c).toEmbedding

theorem mem_cube {c x : Site} {δ : ℕ} : x ∈ cube c δ ↔ radius (x - c) ≤ δ := by
  rw [radius_le,cube,Finset.mem_map_equiv,Equiv.addLeft_symm,← neg_add_eq_sub]
  rfl

theorem card_cube (c : Site) (δ : ℕ) : (cube c δ).card = (2 * δ + 1) ^ 3 := by
  rw [cube,Finset.card_map,Pressure.box_card]

theorem mem_shell {a : ℝ} {L R : ℕ} {x : Site} :
    x ∈ shell a L R ↔ radius x ≤ L * R ∧ a * R ≤ radius x := by
  rw [shell,Finset.mem_filter,radius_le]

theorem axis_add (r s : ℕ) : axis (r + s) = axis r + axis s := by
  rw [axis,axis,axis,← Pi.single_add,Nat.cast_add]

/-- A displacement along the axis with two small errors. -/
theorem shift_radius {c c' x y : Site} {t δ : ℕ} (hc : c' = c + axis t)
    (hx : radius (x - c) ≤ δ) (hy : radius (y - c') ≤ δ) :
    y - x = axis t + ((y - c') - (x - c)) ∧ radius ((y - c') - (x - c)) ≤ 2 * δ ∧
      t ≤ radius (y - x) + 2 * δ ∧ radius (y - x) ≤ t + 2 * δ := by
  have he : y - x = axis t + ((y - c') - (x - c)) := by rw [hc]; abel
  have hw : radius ((y - c') - (x - c)) ≤ 2 * δ := by
    have := radius_add (y - c') (-(x - c))
    rw [radius_neg,← sub_eq_add_neg] at this
    omega
  refine ⟨he,hw,?_,?_⟩
  · have h := radius_add (y - x) (-((y - c') - (x - c)))
    rw [radius_neg] at h
    nth_rewrite 1 [he] at h
    rw [add_neg_cancel_right,radius_axis] at h
    omega
  · have h := radius_add (axis t) ((y - c') - (x - c))
    rw [← he,radius_axis] at h
    omega

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The ends in two sets seen from the double label fill a part of the shell. -/
theorem triple_sum (h : Threshold.BoundaryState β ν) (hp : ∀ x u v, 0 ≤ triple i j ν x u v)
    {S U V : Finset Site} {x : Site} (hU : ∀ u ∈ U, u - x ∈ S) (hV : ∀ v ∈ V, v - x ∈ S) :
    ∑ u ∈ U, ∑ v ∈ V, triple i j ν x u v ≤ ∑ u ∈ S, ∑ v ∈ S, triple i j ν 0 u v := by
  have hi (U : Finset Site) : Set.InjOn (fun u : Site => u - x) U := fun _ _ _ _ h => sub_left_injective h
  have hs {U : Finset Site} (hU : ∀ u ∈ U, u - x ∈ S) : U.image (fun u => u - x) ⊆ S :=
    Finset.image_subset_iff.mpr hU
  calc ∑ u ∈ U, ∑ v ∈ V, triple i j ν x u v
      = ∑ u ∈ U, ∑ v ∈ V, triple i j ν 0 (u - x) (v - x) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          triple_translate h.stationary x u v
    _ = ∑ u ∈ U.image (fun u => u - x), ∑ v ∈ V.image (fun v => v - x), triple i j ν 0 u v := by
        rw [Finset.sum_image (hi U)]
        exact Finset.sum_congr rfl fun u _ => (Finset.sum_image (hi V)).symm
    _ ≤ ∑ u ∈ U.image (fun u => u - x), ∑ v ∈ S, triple i j ν 0 u v :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg (hs hV)
          fun v _ _ => hp _ _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hs hU)
        fun u _ _ => Finset.sum_nonneg fun v _ => hp _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end

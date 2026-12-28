module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube

/-! A single constant works on both sides of the cut for all positive radii
and every inverse temperature between zero and the susceptibility threshold.
The radius-one bound follows from a binary capacity profile. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics NonGaussian
open NonGaussian.Threshold (betaChi_pos)

namespace Angle

theorem finite_response (D S T : Finset Site) (hd : Disjoint S T) :
    ∃ C : ℝ, UniformCross D S T C := by
  let f := supported D S 1
  refine ⟨LayerBridge.Capacity.cost (start D) (stop D) (fun _ => betaChi) f, ?_⟩
  intro t _
  refine Stiffness.Slab.kernel_capacity (N := 2) (i := 0) (j := 1)
    (u := start D) (v := stop D) (J := fun _ => betaChi)
    (f := supported D S t) (g := supported D T t) (r := f)
    (by decide) (fun _ => betaChi_pos.le) ?_ ?_
  · intro x
    by_cases hx : x.val ∈ S <;> simp [f,supported,hx]
  · intro x
    by_cases hx : x.val ∈ S
    · simp [supported,Finset.disjoint_left.mp hd hx]
    · simp [f,supported,hx]

theorem UniformCross.mono {D S T : Finset Site} {C C' : ℝ}
    (h : UniformCross D S T C) (hle : C ≤ C') : UniformCross D S T C' :=
  fun t ht => (h t ht).trans hle

theorem uniformCross_inner_all (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      UniformCross (box (4*n)) (box n) (cubeWall (4*n)) C := by
  obtain ⟨C,hC,hbound⟩ := uniformCross_inner_of_boundedTwist h
  obtain ⟨C₁,h₁⟩ := finite_response (box (4*1)) _ _ (cube_disjoint (by decide : 0 < 1))
  refine ⟨max C C₁, hC.trans_le (le_max_left _ _), ?_⟩
  intro n hn
  rcases eq_or_ne n 1 with rfl|hne
  · exact h₁.mono (le_max_right _ _)
  · exact (hbound n (by omega)).mono (le_max_left _ _)

end Angle

/-- One constant controls both partition ratios, uniformly under heating. -/
theorem heatedPinning (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 ≤ b → b ≤ betaChi → ∀ n : ℕ, 0 < n →
      Cost b (box (4*n)) (box n) (cubeWall (4*n)) C ∧
      ∀ m : ℕ, 8*n ≤ m →
        Cost b (box m \ box (4*n)) (box m \ box (8*n)) (cubeWall (4*n+1)) C := by
  obtain ⟨C,hC,hinner⟩ := Angle.uniformCross_inner_all h
  refine ⟨Real.exp (2 * (125 * C)), Real.exp_pos _, ?_⟩
  intro b hb hb' n hn
  have h₁ := hinner n hn
  constructor
  · have hl : C ≤ 125 * C := by linarith
    exact (h₁.mono hl).cost_le (cube_disjoint hn) hb hb'
  · intro m _
    have hd : Disjoint (box m \ box (8*n)) (cubeWall (4*n+1)) := by
      refine Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 ?_
      exact Angle.box_le_box (by omega) (Finset.mem_sdiff.mp hy).1
    exact (Angle.uniformCross_annulus hn h₁ _ _
      (fun _ hx => (Finset.mem_sdiff.mp hx).2)).cost_le hd hb hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end

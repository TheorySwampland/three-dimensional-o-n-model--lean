module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Fibre

/-! The two endpoint maps as successive one-block identifications.
The external root is untouched when pinning the second block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge

def left (s N : ℕ) : Finset ↥(box N) :=
  Finset.univ.filter (fun x => x.val ∈ box s)

def right (s N : ℕ) : Finset ↥(box N) :=
  Finset.univ.filter (fun x => x.val - Wire.center s ∈ box s)

@[simp] theorem mem_left {s N : ℕ} {x : ↥(box N)} : x ∈ left s N ↔ x.val ∈ box s := by
  simp [left]

@[simp] theorem mem_right {s N : ℕ} {x : ↥(box N)} :
    x ∈ right s N ↔ x.val - Wire.center s ∈ box s := by
  simp [right]

theorem right_eq (s N : ℕ) : Wire.right s N = Ring.Patch.oneRoot (right s N) := by
  funext x
  simp [Wire.right, Ring.Patch.oneRoot]

theorem both_eq (s N : ℕ) :
    Wire.both s N = Ring.Patch.root (left s N) (right s N) := by
  funext x
  by_cases h : x.val - Wire.center s ∈ box s <;>
    simp [Wire.both, Wire.right, Ring.Patch.root, h]

theorem twoEnds_eq {β : ℝ} (hb : 0 ≤ β) (s N : ℕ) :
    Wire.twoEnds hb s N = Ring.Patch.τ (freeGraph hb (box N)) (left s N) (right s N) := by
  rw [Wire.twoEnds, both_eq, response_one]
  rfl

theorem disjoint {s : ℕ} (hs : 1 ≤ s) (N : ℕ) : Disjoint (left s N) (right s N) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have ha := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (mem_left.mp hx) 0)).2
  have hb := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (mem_right.mp hy) 0)).1
  rw [Pi.sub_apply, Wire.center, Pi.single_eq_same] at hb
  omega

theorem both_comp {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    Wire.both s N = Ring.Patch.oneRoot ((left s N).image some) ∘ Wire.right s N := by
  funext x
  by_cases h : x ∈ left s N
  · have hh := Finset.disjoint_left.mp (disjoint hs N) h
    simp [Wire.both, Wire.right, Ring.Patch.oneRoot, mem_left.mp h, mem_right.not.mp hh]
  by_cases hy : x ∈ right s N
  · simp [Wire.both, Wire.right, Ring.Patch.oneRoot, mem_left.not.mp h, mem_right.mp hy]
  simp [Wire.both, Wire.right, Ring.Patch.oneRoot, mem_left.not.mp h, mem_right.not.mp hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

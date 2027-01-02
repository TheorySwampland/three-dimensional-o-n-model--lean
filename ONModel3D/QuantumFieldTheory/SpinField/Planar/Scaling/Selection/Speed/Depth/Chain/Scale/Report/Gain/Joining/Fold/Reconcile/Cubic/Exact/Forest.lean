module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Word

/-! The containment forest of the signed image has the same children and
roots, with both singletons and chains indexed by their actual occurrences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Motion

open Network Diagram Diagram.Forest
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    (p : Motion a x y)

def vertex : Branch s ≃ Branch s' := Equiv.sumCongr p.leg p.ring

theorem vertex_leg (i : Leg s) : p.vertex (.inl i) = .inl (p.leg i) := rfl

theorem vertex_ring (i : Chain s) : p.vertex (.inr i) = .inr (p.ring i) := rfl

theorem center_eq (i : Branch s) :
    center y (first (p.vertex i)) = point_linear a.1 (center x (first i)) := by
  cases i with
  | inl i => rw [p.vertex_leg,first,first,center,center,p.pin]
  | inr i => rw [p.vertex_ring,first,first,center,center,p.seat]

theorem inner_eq (A B : ℝ) (i : Branch s) :
    innerRadius A B y (p.vertex i) = innerRadius A B x i := by
  cases i with
  | inl i => rfl
  | inr i =>
    simp only [p.vertex_ring,innerRadius,first,Diagram.lower,Diagram.size,p.seat,Fin.val_zero]

theorem outer_eq (A B : ℝ) (i : Branch s) :
    outer A B y (p.vertex i) = outer A B x i := by
  cases i with
  | inl i => simp only [p.vertex_leg,outer,last,upper,Diagram.size,p.pin]
  | inr i => simp only [p.vertex_ring,outer,last,upper,Diagram.size,Fin.val_last,p.seat,p.length]

theorem nested (A B : ℝ) (i j : Branch s) :
    BranchInside A B y (p.vertex i) (p.vertex j) ↔ BranchInside A B x i j := by
  rw [BranchInside,BranchInside,p.center_eq,p.center_eq,← map_sub,Cube.radius_spin,p.outer_eq,
    p.inner_eq]

theorem children (A B : ℝ) (v : Option (Branch s)) (j : Branch s) :
    j ∈ Forest.children A B x Finset.univ v ↔
      p.vertex j ∈ Forest.children A B y Finset.univ (v.map p.vertex) := by
  cases v with
  | none =>
    simp only [mem_children,Finset.mem_univ,true_and,Option.map_none,IsParent,forall_const]
    constructor
    · intro h z
      obtain ⟨k,rfl⟩ := p.vertex.surjective z
      exact mt (p.nested A B j k).mp (h k)
    exact fun h k => mt (p.nested A B j k).mpr (h (p.vertex k))
  | some i =>
    simp only [mem_children,Finset.mem_univ,true_and,Option.map_some,IsParent,forall_const,p.nested]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h z
      obtain ⟨k,rfl⟩ := p.vertex.surjective z
      rw [p.nested,p.nested]
      exact h k
    intro h k
    have he := h (p.vertex k)
    rw [p.nested,p.nested] at he
    exact he

theorem roots (A B : ℝ) (j : Branch s) :
    j ∈ Forest.roots A B x Finset.univ ↔ p.vertex j ∈ Forest.roots A B y Finset.univ :=
  p.children A B none j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Motion
end
